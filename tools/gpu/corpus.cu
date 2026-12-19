// Replay checked Rust traces without padding the whole batch to the longest script.
#include <cuda_runtime.h>
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

#define CUDA(call) do { auto err = (call); if (err != cudaSuccess) { \
    fprintf(stderr, "%s: %s\n", #call, cudaGetErrorString(err)); exit(2); } } while (0)
#define HD __host__ __device__
using U = unsigned;
#include "graph.cuh"
#include "trace.cuh"

constexpr U THREADS = 128;
struct Block { U offset, base; };
struct Record { U offset, words, rows; };

// Per-script IDs, never global offsets, cross the wire. Encode absent parents
// as 0xffff; if any other field collides with it use the wide graph instead.
bool narrow(const U *src, unsigned short *dst, size_t count) {
    U maxValue = 0;
    for (size_t i=0; i<count; ++i) {
        U x = src[i];
        maxValue = std::max(maxValue, x==NONE ? 0u : x);
        dst[i] = static_cast<unsigned short>(x);
    }
    return maxValue < 65535;
}

__global__ void expand(const unsigned short *src, U *dst, U count) {
    U i=blockIdx.x*blockDim.x+threadIdx.x;
    if (i<count) dst[i] = src[i]==65535 ? NONE : U(src[i]);
}

// Offsets and lengths are established once on the host. Only well-framed
// records can enter the graph; the device checks every term and step.
std::vector<Record> parse(const U *p, U words) {
    std::vector<Record> records;
    U offset=0;
    while (offset<words) {
        if (words-offset<7) return {};
        Header h;
        memcpy(&h,p+offset,sizeof h);
        size_t n = 7ull+3ull*h.nt+6ull*h.ns+h.nh;
        if (!h.nt || !h.ns || h.root>=h.ns || h.goal>=h.nt || h.theory>2 ||
            h.classical>1 || n>words-offset) return {};
        records.push_back({offset,U(n),std::max(h.nt,h.ns)});
        offset+=n;
    }
    return records;
}

__global__ void check(const U *data, const Block *blocks, U *bad) {
    Block b = blocks[blockIdx.x];
    Trace v(data+b.offset);
    U i = b.base+threadIdx.x;
    if ((i<v.h.nt && !v.term(i)) || (i<v.h.ns && !v.step(i)))
        atomicMin(bad,blockIdx.x*THREADS+i-b.base);
}

bool cpu(const U *data, const std::vector<Record>& records) {
    for (size_t k=0; k<records.size(); ++k) {
        Trace v(data+records[k].offset);
        for (U i=0; i<v.h.nt; ++i) if (!v.term(i)) {
            fprintf(stderr,"invalid script=%zu term=%u tag=%u a=%u b=%u\n",k,i,v.t[i].tag,v.t[i].a,v.t[i].b);
            return false;
        }
        for (U i=0; i<v.h.ns; ++i) if (!v.step(i)) {
            Step x=v.s[i];
            fprintf(stderr,"invalid script=%zu step=%u op=%u prop=%u parents=%u,%u hyps=%u\n",
                    k,i,x.op,x.prop,x.a,x.b,x.len);
            return false;
        }
    }
    return true;
}

using Clock = std::chrono::steady_clock;
template<class F> void measure(const char *label, int rounds, F run) {
    std::vector<double> us;
    for (int i=-3; i<rounds; ++i) {
        auto start=Clock::now();
        if (!run()) { fprintf(stderr,"%s failed\n",label); exit(1); }
        if (i>=0) us.push_back(std::chrono::duration<double,std::micro>(Clock::now()-start).count());
    }
    std::sort(us.begin(),us.end());
    printf(" %s=%.2fus",label,us[rounds/2]);
}

int main(int argc,char **argv) {
    if (argc!=4) return 2;
    int rounds=atoi(argv[2]), queries=atoi(argv[3]);
    if (rounds<1 || rounds>1001 || queries<0) return 2;
    FILE *in=fopen(argv[1],"rb");
    if (!in || fseek(in,0,SEEK_END)) return 2;
    long size=ftell(in);
    if (size<=0 || size%4 || size>(1L<<30)) return 2;
    rewind(in);
    U *host, *device, *bad, *result;
    CUDA(cudaMallocHost(&host,size));
    if (fread(host,1,size,in)!=size_t(size)) return 2;
    fclose(in);
    auto records=parse(host,size/4);
    if (records.empty() || size_t(queries)>records.size()) {
        fprintf(stderr,"invalid trace framing or query count\n"); return 2;
    }
    size_t nt=0,ns=0;
    U theories[3]={}, ops[OP_AX_CHOICE+1]={};
    for (auto r: records) {
        Trace v(host+r.offset);
        nt+=v.h.nt; ns+=v.h.ns; ++theories[v.h.theory];
        for (U i=0; i<v.h.ns; ++i) if (v.s[i].op<=OP_AX_CHOICE) ++ops[v.s[i].op];
    }
    printf("scripts=%zu pa=%u zf=%u zfc=%u terms=%zu steps=%zu rules=%zu bytes=%ld\n",
           records.size(),theories[0],theories[1],theories[2],nt,ns,
           size_t(std::count_if(ops+1,ops+OP_AX_CHOICE+1,[](U n){return n!=0;})),size);
    bool valid=cpu(host,records);
    if (valid) measure("cpu",rounds,[&]{return cpu(host,records);});

    std::vector<Block> schedule;
    auto add = [&](U offset, U rows) {
        for (U i=0; i<rows; i+=THREADS) schedule.push_back({offset,i});
    };
    size_t fixed=records.size()-queries;
    for (size_t i=0; i<fixed; ++i) add(records[i].offset,records[i].rows);
    // The mutable suffix has room for the largest query. The graph's grid
    // never changes, and rows outside the current query return immediately.
    U slot=queries ? records[fixed].offset : size/4, maxRows=0, maxWords=0;
    std::vector<U> input;
    if (queries) {
        input.assign(host+slot,host+size/4);
        for (size_t i=fixed; i<records.size(); ++i) {
            maxRows=std::max(maxRows,records[i].rows);
            maxWords=std::max(maxWords,records[i].words);
        }
        add(slot,maxRows);
    }
    size_t capacity=(slot+maxWords)*sizeof(U);
    Block *blocks;
    cudaStream_t stream;
    CUDA(cudaStreamCreateWithFlags(&stream,cudaStreamNonBlocking));
    CUDA(cudaMalloc(&device,capacity));
    CUDA(cudaMalloc(&bad,sizeof(U)));
    CUDA(cudaMallocHost(&result,sizeof(U)));
    CUDA(cudaMalloc(&blocks,schedule.size()*sizeof(Block)));
    CUDA(cudaMemcpyAsync(blocks,schedule.data(),schedule.size()*sizeof(Block),cudaMemcpyHostToDevice,stream));
    CUDA(cudaStreamSynchronize(stream));
    auto body=[&]{
        CUDA(cudaMemsetAsync(bad,255,sizeof(U),stream));
        check<<<schedule.size(),THREADS,0,stream>>>(device,blocks,bad);
        CUDA(cudaGetLastError());
        CUDA(cudaMemcpyAsync(result,bad,sizeof(U),cudaMemcpyDeviceToHost,stream));
    };
    {
        Replay graph(stream,device,host,capacity,body);
        auto replay=[&](size_t pos,size_t n){ graph.launch(pos,n); return *result==NONE; };
        bool gpu=replay(0,queries ? (slot+records[fixed].words)*sizeof(U) : capacity);
        if (!queries && gpu!=valid) { fprintf(stderr,"CPU/GPU mismatch at lane %u\n",*result); return 2; }
        if (!gpu) { fprintf(stderr,"GPU rejected lane %u\n",*result); return 1; }
        if (!queries) {
            auto plain=[&](bool upload){
                if (upload) CUDA(cudaMemcpyAsync(device,host,capacity,cudaMemcpyHostToDevice,stream));
                body(); CUDA(cudaStreamSynchronize(stream)); return *result==NONE;
            };
            measure("plain_upload",rounds,[&]{return plain(true);});
            measure("graph_upload",rounds,[&]{return replay(0,capacity);});
            measure("plain_resident",rounds,[&]{return plain(false);});
            measure("graph_resident",rounds,[&]{return replay(0,0);});
            // Mutate the last proof, then verify the next launch sees the repair.
            U offset=records.back().offset;
            Trace last(host+offset);
            U word=offset+7+3*last.h.nt+6*last.h.root;
            U saved=host[word];
            host[word]=NONE;
            if (replay(4ull*word,4) || replay(0,0)) return 2;
            host[word]=saved;
            if (!replay(4ull*word,4) || !replay(0,0)) return 2;
            unsigned short *packed, *wire;
            CUDA(cudaMallocHost(&packed,capacity/2));
            if (narrow(host,packed,capacity/4)) {
                CUDA(cudaMalloc(&wire,capacity/2));
                {
                    Replay compact(stream,wire,packed,capacity/2,[&]{
                        expand<<<(capacity/4+255)/256,256,0,stream>>>(wire,device,capacity/4);
                        CUDA(cudaGetLastError());
                        body();
                    });
                    printf(" wire_bytes=%zu",capacity/2);
                    auto upload=[&]{compact.launch(0,capacity/2); return *result==NONE;};
                    measure("graph_wire16",rounds,upload);
                    measure("pack+wire16",rounds,[&]{return narrow(host,packed,capacity/4) && upload();});
                    packed[word]=65535;
                    if (upload()) return 2;
                    packed[word]=static_cast<unsigned short>(saved);
                    if (!upload()) return 2;
                    std::vector<U> decoded(capacity/4);
                    CUDA(cudaMemcpy(decoded.data(),device,capacity,cudaMemcpyDeviceToHost));
                    if (memcmp(decoded.data(),host,capacity)!=0) return 2;
                }
                CUDA(cudaFree(wire));
            } else printf(" wire16=wide-fallback");
            CUDA(cudaFreeHost(packed));
        } else {
            printf(" fixed=%zu fixed_bytes=%zu query_count=%d query_bytes=%zu max_query_bytes=%zu",
                   fixed,slot*sizeof(U),queries,input.size()*sizeof(U),maxWords*sizeof(U));
            auto sweep=[&](bool full){
                for (size_t i=fixed; i<records.size(); ++i) {
                    auto r=records[i];
                    memcpy(host+slot,input.data()+r.offset-slot,r.words*sizeof(U));
                    size_t begin=full ? 0 : slot;
                    if (!replay(begin*sizeof(U),(slot+r.words-begin)*sizeof(U))) {
                        fprintf(stderr,"GPU rejected query %zu\n",i-fixed); return false;
                    }
                }
                return true;
            };
            measure("query_sweep",rounds,[&]{return sweep(false);});
            measure("full_sweep",rounds,[&]{return sweep(true);});
            if (!valid) return 2;
        }
    }
    CUDA(cudaFree(blocks)); CUDA(cudaFree(device)); CUDA(cudaFree(bad));
    CUDA(cudaFreeHost(result)); CUDA(cudaFreeHost(host)); CUDA(cudaStreamDestroy(stream));
    puts(" trace-recheck-pass");
}
