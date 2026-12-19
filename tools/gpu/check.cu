// Experimental, untrusted. Input: little-endian pack.py certificate on stdin.
#include <cuda_runtime.h>
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>

#define CUDA(call) do { auto err = (call); if (err != cudaSuccess) { \
    fprintf(stderr, "%s: %s\n", #call, cudaGetErrorString(err)); exit(2); } } while (0)
#define HD __host__ __device__
#include "graph.cuh"
using U = unsigned;
struct Header { U nt, ns, goal; };
struct Row { unsigned char op, a, b, out; };
static_assert(sizeof(Row) == 4 && sizeof(U) == 4);

// Each plane is a word across a batch of proofs. CPU uses stride one.
struct Proof {
    const U *data;
    U stride;
    Header h;
    HD Row row(U i) const {
        U w = data[i * stride];
        return {static_cast<unsigned char>(w), static_cast<unsigned char>(w >> 8),
                static_cast<unsigned char>(w >> 16), static_cast<unsigned char>(w >> 24)};
    }
    HD Row step(U i) const { return row(h.nt + i); }
    HD U mask(U i) const { return data[(h.nt + h.ns + i) * stride]; }
    HD bool term_ok(U i) const {
        Row t = row(i);
        if (t.out) return false;
        if (!t.op) return t.a < 4 && !t.b; // False, p, q, r : Prop
        return t.op <= 3 && t.a < i && t.b < i;
    }
    // Even invalid certificates are read concurrently. Never assume another
    // thread has already checked a child's index or a parent's conclusion.
    HD bool is(U id, U op, U a, U b) const {
        if (id >= h.nt) return false;
        Row t = row(id);
        return t.op == op && t.a == a && t.b == b;
    }
    HD bool step_ok(U i) const {
        Row s = step(i);
        U a = s.a, b = s.b, c = s.out, m = mask(i);
        if (c >= h.nt || (i + 1 == h.ns && (m || c != h.goal))) return false;
        if (s.op == 0) return !b && a == c && a < 32 && m == (1u << a);
        if (s.op == 1) return a < i && b < i && is(step(b).out, 1, step(a).out, c)
                            && m == (mask(a) | mask(b));
        if (s.op == 2) return a < i && b < 32 && (mask(a) & (1u << b))
                            && m == (mask(a) ^ (1u << b)) && is(c, 1, b, step(a).out);
        Row t = row(c);
        if (m || a >= h.nt || b >= h.nt || t.op != 1 || t.b >= h.nt) return false;
        Row r = row(t.b);
        switch (s.op) {
        case 3: return t.a == a && is(t.b, 1, b, a);
        case 4: case 5: return is(t.a, 2, a, b) && t.b == (s.op == 4 ? a : b);
        case 6: return t.a == a && r.op == 1 && r.a == b && is(r.b, 2, a, b);
        case 7: return is(t.a, 1, a, b) && r.op == 1 && is(r.a, 1, b, a) && is(r.b, 3, a, b);
        default: return false;
        }
    }
};

// Host validates sizes before transposing. The header plane is immutable.
HD Proof view(const U *data, U stride) {
    U w = *data;
    return {data + stride, stride, {1 + (w & 255), 1 + ((w >> 8) & 255), w >> 16}};
}

// One warp reads the same local constraint of 32 independent certificates.
// mode 1: terms, 2: inferences, 3: both in a single launch.
template<int mode, bool direct = false>
__global__ void verify(const U *data, U count, U *bad, U words = 0) {
    U p = blockIdx.x * blockDim.x + threadIdx.x, i = blockIdx.y;
    if (p >= count) return;
    Proof v = direct ? view(data + p*words, 1) : view(data + p, count);
    if (((mode & 1) && i < v.h.nt && !v.term_ok(i)) ||
        ((mode & 2) && i < v.h.ns && !v.step_ok(i))) atomicExch(bad, 1u);
}

bool cpu(const U *data, U words, U count) {
    bool ok = true;
    for (U p = 0; p < count; ++p) {
        Proof v = view(data + p * words, 1);
        for (U i = 0; i < v.h.nt; ++i) ok &= v.term_ok(i);
        for (U i = 0; i < v.h.ns; ++i) ok &= v.step_ok(i);
    }
    return ok;
}

struct Chunk {
    cudaStream_t stream;
    U *host, *device, *bad, *result;
    U count;
    size_t bytes;

    void init(U words, U n) {
        count = n;
        bytes = words * n * sizeof(U);
        CUDA(cudaStreamCreateWithFlags(&stream, cudaStreamNonBlocking));
        CUDA(cudaMallocHost(&host, bytes));
        CUDA(cudaMallocHost(&result, sizeof(U)));
        CUDA(cudaMalloc(&device, bytes));
        CUDA(cudaMalloc(&bad, sizeof(U)));
    }
    void transpose(const U *batch, U words) {
        for (U start = 0; start < count; start += 32)
            for (U i = 0; i < words; ++i)
                for (U p = start; p < std::min(start+32, count); ++p)
                    host[i*count+p] = batch[p*words+i];
    }
    void submit(Header h, bool upload, bool fused, U directWords) {
        if (upload) CUDA(cudaMemcpyAsync(device, host, bytes, cudaMemcpyHostToDevice, stream));
        CUDA(cudaMemsetAsync(bad, 0, sizeof(U), stream));
        U x = (count + 127) / 128;
        if (directWords) {
            verify<3,true><<<dim3(x, std::max(h.nt, h.ns)), 128, 0, stream>>>(device, count, bad, directWords);
        } else if (fused) {
            verify<3><<<dim3(x, std::max(h.nt, h.ns)), 128, 0, stream>>>(device, count, bad);
        } else {
            verify<1><<<dim3(x, h.nt), 128, 0, stream>>>(device, count, bad);
            verify<2><<<dim3(x, h.ns), 128, 0, stream>>>(device, count, bad);
        }
        CUDA(cudaGetLastError());
        CUDA(cudaMemcpyAsync(result, bad, sizeof(U), cudaMemcpyDeviceToHost, stream));
    }
    ~Chunk() {
        cudaFreeHost(host); cudaFreeHost(result); cudaFree(device); cudaFree(bad);
        cudaStreamDestroy(stream);
    }
};

template<class F> void measure(const char *label, int rounds, bool expected, F run) {
    std::vector<double> times;
    for (int j = -3; j < rounds; ++j) {
        using Clock = std::chrono::steady_clock;
        auto start = Clock::now();
        bool ok = run();
        auto end = Clock::now();
        if (ok != expected) { fprintf(stderr, "%s mismatch\n", label); exit(2); }
        if (j >= 0) times.push_back(std::chrono::duration<double, std::micro>(end-start).count());
    }
    std::sort(times.begin(), times.end());
    printf(" %s=%.2fus", label, times[rounds/2]);
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    int copies = atoi(argv[1]), rounds = atoi(argv[2]);
    if (copies < 1 || copies > 262144 || rounds < 1 || rounds > 1001) return 2;
    Header limits{};
    U words = 0, steps = 0;
    std::vector<std::vector<U>> proofs;
    for (;;) {
        Header h;
        size_t got = fread(&h, 1, sizeof h, stdin);
        if (!got && feof(stdin)) break;
        if (got != sizeof h || !h.nt || !h.ns || h.nt > 256 || h.ns > 256 ||
            h.goal >= h.nt || proofs.size() >= 262144u/copies) return 2;
        limits.nt = std::max(limits.nt, h.nt);
        limits.ns = std::max(limits.ns, h.ns);
        steps += h.ns;
        U n = h.nt + 2*h.ns;
        words = std::max(words, n+1);
        proofs.emplace_back(n+1);
        auto& proof = proofs.back();
        proof[0] = (h.nt-1) | ((h.ns-1)<<8) | (h.goal<<16);
        for (U i = 0; i < n; ++i) {
            U dst = i < h.nt ? i : h.nt + (i-h.nt)/2 + ((i-h.nt)%2)*h.ns;
            if (fread(&proof[1+dst], sizeof(U), 1, stdin) != 1) return 2;
        }
    }
    if (proofs.empty()) return 2;
    int count = copies * proofs.size();
    std::vector<U> batch(size_t(words)*count);
    for (int p = 0; p < count; ++p) {
        const auto& proof = proofs[p % proofs.size()];
        std::copy(proof.begin(), proof.end(), batch.begin()+p*words);
    }
    bool ok = cpu(batch.data(), words, count);
    printf("proofs=%d steps=%u bytes=%zu", count, steps*copies, batch.size()*4);
    measure("cpu", rounds, ok, [&]{ return cpu(batch.data(), words, count); });
    for (int streams : {1, 4}) {
        if (streams > count) continue;
        std::vector<Chunk> chunks(streams);
        for (int i = 0; i < streams; ++i) chunks[i].init(words, count/streams + (i < count%streams));
        auto layout = [&]{
            const U *p = batch.data();
            for (auto &c : chunks) {
                c.transpose(p, words);
                p += c.count*words;
            }
        };
        layout();
        auto run = [&](bool upload, bool fused, U directWords = 0) {
            for (auto &c : chunks) c.submit(limits, upload, fused, directWords);
            bool valid = true;
            for (auto &c : chunks) {
                CUDA(cudaStreamSynchronize(c.stream));
                valid &= !*c.result;
            }
            return valid;
        };
        measure(streams == 1 ? "upload1" : "upload4", rounds, ok, [&]{ return run(true, true); });
        if (streams == 1) {
            measure("split", rounds, ok, [&]{ return run(false, false); });
            measure("fused", rounds, ok, [&]{ return run(false, true); });
            auto &c = chunks.front();
            Replay replay(c.stream, c.device, c.host, c.bytes,
                          [&]{ c.submit(limits, false, true, 0); });
            auto graph = [&](size_t pos, size_t bytes) {
                replay.launch(pos, bytes);
                return !*c.result;
            };
            measure("graph_upload", rounds, ok, [&]{ return graph(0, c.bytes); });
            measure("graph_resident", rounds, ok, [&]{ return graph(0, 0); });
            // Change a real step, check persistence, then restore without a full upload.
            size_t index = (1 + proofs.back()[0] % 256 + 1) * size_t(count) + count - 1;
            if (ok) {
                U saved = c.host[index];
                c.host[index] |= 255;
                if (graph(index*4, 4) || graph(0, 0)) return 2;
                c.host[index] = saved;
                if (!graph(index*4, 4) || !graph(0, 0)) return 2;
            }
            measure("graph_word", rounds, ok, [&]{ return graph(index*4, 4); });
            measure("layout+upload1", rounds, ok, [&]{ layout(); return run(true, true); });
            std::copy(batch.begin(), batch.end(), chunks[0].host);
            measure("direct_upload", rounds, ok, [&]{ return run(true, true, words); });
            measure("direct_resident", rounds, ok, [&]{ return run(false, true, words); });
        }
    }
    puts(ok ? " experimental-pass" : " rejected");
    return ok ? 0 : 1;
}
