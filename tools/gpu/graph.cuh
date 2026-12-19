#pragma once

// Fixed-capacity pinned and device arenas live longer than both executables.
// Capture H2D separately from the body by identifying its explicit first node.
// No recapture when the producer supplies a new contiguous dirty span.
class Replay {
    cudaStream_t stream;
    char *device, *host;
    size_t capacity, offset = 0, length;
    cudaGraph_t graph{};
    cudaGraphExec_t update{}, resident{};
    cudaGraphNode_t copy{};

public:
    template<class Submit>
    Replay(cudaStream_t s, void *dst, void *src, size_t bytes, Submit body)
        : stream(s), device(static_cast<char*>(dst)), host(static_cast<char*>(src)),
          capacity(bytes), length(bytes) {
        CUDA(cudaStreamBeginCapture(stream, cudaStreamCaptureModeThreadLocal));
        body();
        cudaGraph_t ro;
        CUDA(cudaStreamEndCapture(stream, &ro));
        CUDA(cudaGraphInstantiate(&resident, ro, 0));
        CUDA(cudaGraphDestroy(ro));

        CUDA(cudaStreamBeginCapture(stream, cudaStreamCaptureModeThreadLocal));
        CUDA(cudaMemcpyAsync(device, host, capacity, cudaMemcpyHostToDevice, stream));
        body();
        CUDA(cudaStreamEndCapture(stream, &graph));
        size_t roots = 1;
        CUDA(cudaGraphGetRootNodes(graph, &copy, &roots));
        if (roots != 1 || !copy) exit(2);
        CUDA(cudaGraphInstantiate(&update, graph, 0));
    }
    Replay(const Replay&) = delete;
    Replay& operator=(const Replay&) = delete;
    void launch(size_t pos, size_t bytes) {
        if (pos > capacity || bytes > capacity - pos) {
            fprintf(stderr, "invalid graph update range\n");
            exit(2);
        }
        if (bytes && (offset != pos || length != bytes)) {
            CUDA(cudaGraphExecMemcpyNodeSetParams1D(update, copy, device + pos, host + pos,
                                                    bytes, cudaMemcpyHostToDevice));
            offset = pos;
            length = bytes;
        }
        CUDA(cudaGraphLaunch(bytes ? update : resident, stream));
        CUDA(cudaStreamSynchronize(stream));
    }
    ~Replay() {
        cudaGraphExecDestroy(update);
        cudaGraphExecDestroy(resident);
        cudaGraphDestroy(graph);
    }
};
