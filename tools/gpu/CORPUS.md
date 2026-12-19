# CUDA Graph 与真实 ZP 工作负载（实验性 V2）

**这里测量的是已经展开的证明轨迹的复核，不是从源码开始的 GPU 独立验证。**
Rust 先检查源码并提取证书；C++ 和 CUDA 分别依据局部约束重新判定，不把导出的布尔值当成答案。正式 CLI、内核和源码格式未改动。

## 运行

在仓库根目录使用 Python 3、Cargo、支持 `-arch=native` 的 nvcc 和可用 NVIDIA GPU。首次自动编译。切换 GPU/工具链时须重新编译。整个源码导出可能需要数分钟。`--save` 只新建文件；再次测量用 `--replay`，不会调用 Cargo 或读取原脚本。

```bash
python3 tools/gpu/corpus.py --self-test
python3 tools/gpu/corpus.py examples/zero_plus_universal.zp library/set/choice_function.zp
python3 tools/gpu/corpus.py --all --verbose --rounds 51 --save target/my-traces.bin
python3 tools/gpu/corpus.py --replay target/my-traces.bin --rounds 51
python3 tools/gpu/corpus.py --replay target/my-traces.bin --query-tail 216 --rounds 11
python3 tools/gpu/corpus.py library/logic/and_comm.zp \
    --query examples/zero_plus_universal.zp --query library/set/choice_function.zp
```

`--all` 顺序是先 `library` 再 `examples`，各自按路径排序。当前两组各有 173 和 216 份，换版本需重新计数。`--query-tail N` 将最后 N 份作为依次替换的查询，不是同时驻留的 N 份。每份都有完整导入轨迹；并不跨脚本复用 import 的推导或依赖关系。`--query` 适合自选常驻/变化工作集。失败时 `script`、`term`、`step` 索引从零开始；GPU 的 lane 是调度索引而非脚本行号。

## 传输方案

1. **一次建图、多次运行**。[graph.cuh](graph.cuh) 捕获带 H2D 和不带 H2D 的两张图。它们共享稳定的 pinned/device 地址，图内包含清零、检查和取回首个错误索引。每次同步后才复用槽位；没有异步写入仍在读取的内存。全量和驻留都保留普通 stream 对照。
2. **固定前缀 + 单个变长查询槽**。[corpus.cu](corpus.cu) 按 128 行为一个 CTA 建立调度表。常驻部分不按最长证明补齐；尾槽以最大查询分配，边界由当前 header 决定。首轮上传前缀和首个查询，后续用 `cudaGraphExecMemcpyNodeSetParams1D` 只修改源、目的和长度，网格不变。短查询覆盖长查询不会读到旧尾部。生产者直接提供脏区间，不做全量 diff。每轮**仍复核全部常驻证明**和当前查询。`full_sweep` 只改变上传范围，其余一致。此原型在同一进程内预先读齐查询；不是持续监听服务。
3. **缩小线上的数据量**。脚本内部局部编号足以让当前全库无损使用 16 位。`0xffff` 专用于空 parent，其他字段超过 65534 就回退到全宽。传输后在图内展开到相同的 32 位表，再用同一个检查 kernel。`graph_wire16` 从已经打包好的 pinned 缓冲区开始；`pack+wire16` 每轮重新压缩。额外做一次逐字回读与原始数据比较。半宽实验仅对静态批次启用；查询实验使用全宽。

## 真实数据

RTX 5080、CUDA 12.8；389 个源文件（340 PA、42 ZF、7 ZFC），1,144,598 个按脚本去重的二叉 term，676,272 步，203,487 个假设条目。含 591,465 个导入步骤（其中 190,457 个 cached），并非 676,272 条互异推理。未使用合成复制。全库出现 72/73 种 primitive，唯一缺少 `ax_K`，自检另补一份。每个样本为 3 次预热后墙钟中位数；WSL 有调度抖动，一次观测不能代表所有硬件。

| 全库单次复核，51 轮 | 时间 | 每次 H2D |
|---|---:|---:|
| 单线程 CPU 同谓词 | 10.267 ms | — |
| 普通 stream 全传 | 0.847 ms | 30,790,544 B |
| Graph 全传 | 0.885 ms | 30,790,544 B |
| 普通 stream 驻留 | 0.264 ms | 0 |
| Graph 驻留 | 0.263 ms | 0 |
| Graph 预打包 16 位 + 设备展开 | 0.620 ms | 15,395,272 B |
| 主机重新打包 + 同上 | 3.606 ms | 15,395,272 B |

常驻 173 个库脚本（13,726,940 B），依次提交 216 个客户端（共 17,063,604 B，最大 1,162,452 B）。11 轮中位数，**整轮**全传 111.71 ms，仅更新尾槽 43.85 ms，约 2.55×；两者均计入把每个查询复制到 pinned 槽、更新图参数、取回结果和同步。每轮节省 216 次前缀上传。静态批次及整轮均不含解析、Rust 检查、导出、初始文件读取、调度表上传、分配、建图与预热。`cpu` 是全批各复核一次，不能直接和重复复核前缀的 sweep 比。

再用公开 `--all --rounds 51 --save` 从源码运行一次，CPU 检查和导出 144.316 秒，Graph 全传/驻留/预打包分别为 0.921/0.210/0.580 ms。重新载入后 `--query-tail 216 --rounds 11` 全传 110.15 ms，更新尾槽 42.16 ms。两次实验方向一致。

结论：**Graph 本身没有解决带宽问题**。优先驻留不变部分；静态冷传输可在生产端预打包，避免每次重排。GPU 计时不包括最昂贵的 Rust 导出阶段，不能据此宣称替换官方验证器后提速。

## 覆盖与信任边界

- [导出器](export/src/main.rs) 使用 `execute_with_base`、`Execution.steps` 和完整 `proof_dag`。缺图、未知规则、节点和闭合根不一致等都报错。剥离导入前缀后保留有序 parent 和假设；保留同名不同身份的参数。小端 u32：每份 header 为 `nt ns root goal theory classical nh`；随后 `nt × (tag a b)`、`ns × (op prop parent0 parent1 hyp_offset hyp_len)` 和 `nh` 个假设 term ID。atom 的 `a` 为常量编号，参数以 `b` 区分；app 为两个更早的 term。没有版本或身份认证，仅重放同一构建导出的本地可信文件；变更源码、工具链或表后重导。
- [局部谓词](trace.cuh) 检查 term 边界和理论词汇、父边顺序、目标闭合、排序假设集合的精确合并和删除，覆盖 `mp`、两种 congr、两种 rewrite、`forall_intro`、`ex_elim`、`assume`、`deduct`。量词新鲜性按 term ID 搜索，栈 96、访问预算 100 万，超限拒绝。rewrite 校验存在一处合法参数替换，不复核源码指定路径或默认首个位置。
- [模板生成器](templates/src/main.rs) 通过内核例化 64 个公理，将形状编译成 1,786 字节前缀程序。[匹配器](axioms.cuh) 检查理论、经典权限、应用树结构与重复参数的一致性。规则编号见 [tags.h](export/tags.h)。修改规则后可用 `cargo run -q --manifest-path tools/gpu/export/Cargo.toml --target-dir target/gpu -- --tags` 和 `cargo run -q --manifest-path tools/gpu/templates/Cargo.toml --target-dir target/gpu` 分别生成两个表到临时文件后比较；不要直接覆盖正在被编译器读取的头文件。
- **仍依赖 CPU**：源码与目标绑定、参数身份和 term 唯一性、sort 重建、分离/替换的一阶模式检查、import 与宏展开。CPU/GPU 复核共享谓词，不能排除共同错误。自检覆盖真实样例、坏父边/假设/公理/索引/目标、截断、最后一个变长查询失败；全量路径另测篡改、驻留拒绝与恢复。不要依靠此工具接受未受信任的证明。
