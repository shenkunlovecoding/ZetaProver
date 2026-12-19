// V3: the first logical verdict on an untrusted derivation comes from CUDA.
#include <cuda_runtime.h>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#define CUDA(call) do { auto err=(call); if (err!=cudaSuccess) { \
    fprintf(stderr,"%s: %s\n",#call,cudaGetErrorString(err)); exit(2); } } while (0)
#define HD __host__ __device__
using U=unsigned;
#include "arena.hpp"
#include "graph.cuh"

constexpr U WIDTH=128;
struct Block { U doc, base; };
struct Layout { U nt, nd, scopes, docs, blocks, payload; };

__global__ void verify(const U *p, Layout layout, U *error) {
    Arena arena{reinterpret_cast<const Term*>(p),reinterpret_cast<const Scope*>(p+layout.scopes),layout.nt};
    auto docs=reinterpret_cast<const Document*>(p+layout.docs);
    Block b=reinterpret_cast<const Block*>(p+layout.blocks)[blockIdx.x];
    U i=b.base+threadIdx.x;
    U why=0;
    if (b.doc==NONE) {
        if (i<layout.nt && !arena.valid(i,layout.nd)) why=1;
    } else {
        Typed v(docs[b.doc],arena,p+layout.payload);
        if (i<v.d.ntypes && !v.type(i)) why=2;
        else if (i<v.d.nw && !v.witness(i)) why=3;
        else if (i<v.d.h.ns && !v.step(i)) why=4;
    }
    if (why && atomicCAS(error,0u,why)==0) {
        error[1]=b.doc;
        error[2]=i;
    }
}

using Clock=std::chrono::steady_clock;
int main(int argc,char **argv) {
    if (argc!=5) return 2;
    int rounds=atoi(argv[3]);
    require(rounds>0 && rounds<=1001,"rounds");
    Input raw(argv[1]), sorts(argv[2]);
    auto start=Clock::now();
    Batch batch(raw,sorts,atoi(argv[4])!=0);
    std::vector<Block> blocks;
    auto schedule=[&](U doc,U n) {
        for (U i=0;i<n;i+=WIDTH) blocks.push_back({doc,i});
    };
    schedule(NONE,batch.terms.size());
    for (const Document &d:batch.docs) schedule(d.id,std::max({d.h.ns,d.nw,d.ntypes}));
    Layout layout{};
    layout.nt=batch.terms.size();
    layout.nd=batch.docs.size();
    size_t words=0;
    auto reserve=[&](const auto& rows) {
        U pos=words;
        words+=rows.size()*(sizeof(rows[0])/sizeof(U));
        require(words<NONE,"oversized device batch");
        return pos;
    };
    reserve(batch.terms);
    layout.scopes=reserve(batch.scope);
    layout.docs=reserve(batch.docs);
    layout.blocks=reserve(blocks);
    layout.payload=reserve(batch.data);
    size_t bytes=words*sizeof(U);
    printf("scripts=%u steps=%zu local_terms=%zu arena_terms=%u witnesses=%zu bytes=%zu merge_ms=%.3f\n",
           layout.nd,batch.steps,batch.local,layout.nt,batch.witnesses,bytes,
           std::chrono::duration<double,std::milli>(Clock::now()-start).count());
    U *host,*device,*error,*result;
    cudaStream_t stream;
    CUDA(cudaStreamCreateWithFlags(&stream,cudaStreamNonBlocking));
    CUDA(cudaMallocHost(&host,bytes));
    CUDA(cudaMalloc(&device,bytes));
    CUDA(cudaMallocHost(&result,3*sizeof(U)));
    CUDA(cudaMalloc(&error,3*sizeof(U)));
    auto store=[&](U pos,const auto& rows) {
        memcpy(host+pos,rows.data(),rows.size()*sizeof(rows[0]));
    };
    store(0,batch.terms);
    store(layout.scopes,batch.scope);
    store(layout.docs,batch.docs);
    store(layout.blocks,blocks);
    store(layout.payload,batch.data);
    {
        Replay graph(stream,device,host,bytes,[&]{
            CUDA(cudaMemsetAsync(error,0,3*sizeof(U),stream));
            verify<<<blocks.size(),WIDTH,0,stream>>>(device,layout,error);
            CUDA(cudaGetLastError());
            CUDA(cudaMemcpyAsync(result,error,3*sizeof(U),cudaMemcpyDeviceToHost,stream));
        });
        auto run=[&](size_t n) {
            graph.launch(0,n);
            if (result[0]) {
                const char *reason[]={"ok","scope","type","witness","inference"};
                fprintf(stderr,"GPU rejected %s doc=%u row=%u\n",reason[result[0]],result[1],result[2]);
                exit(1);
            }
        };
        for (size_t n:{bytes,size_t(0)}) {
            std::vector<double> us;
            for (int j=-2;j<rounds;++j) {
                auto t=Clock::now();
                run(n);
                if (j>=0) us.push_back(std::chrono::duration<double,std::micro>(Clock::now()-t).count());
            }
            std::sort(us.begin(),us.end());
            printf("%s=%.2fus ",n ? "graph_upload" : "graph_resident",us[rounds/2]);
        }
        puts("experimental-typed-pass");
    }
    CUDA(cudaFreeHost(host)); CUDA(cudaFreeHost(result));
    CUDA(cudaFree(device)); CUDA(cudaFree(error)); CUDA(cudaStreamDestroy(stream));
}
