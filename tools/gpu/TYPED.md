# V3：不先完成内核验证的候选证书

实验结论：当前 389 个样例可以在不完成官方 Rust kernel 验证的情况下导出与 V2 完全相同的候选轨迹，再在 GPU 上检查推理和显式类型证据。**实验通过不能用于签发 `Thm`**。正式证明仍请运行 `zetaprover check`。

## 复现

在仓库根目录，使用 Linux/WSL、Python 3、Cargo、nvcc 和 CUDA GPU。新目录 `--save` 保存小端 `trace`（V2 布局）和 `sorts`（V3 显式证据），不保存任何通过标志。静态批次使用 CUDA Graph；V2 变长查询槽和 16 位传输仍是独立实验。

```bash
python3 tools/gpu/typed.py --self-test
python3 tools/gpu/typed.py library/logic/imp_identity.zp library/set/choice_function.zp
python3 tools/gpu/typed.py --all --rounds 51 --save target/my-v3
python3 tools/gpu/typed.py --replay target/my-v3 --no-share --rounds 51
python3 tools/gpu/typed.py --replay target/my-v3 --rounds 51
cargo test --manifest-path tools/gpu/witness/Cargo.toml --target-dir target/gpu
```

`--replay` 跳过导出和类型生成，仍重新构建本批次的 arena。`--raw FILE` 为已有 V2 格式轨迹生成类型证据，不代表其来源未经预验。要独立检查差分，另外执行以下命令；V3 本身不调用 V2 作为回退：

```bash
python3 tools/gpu/corpus.py --all --save target/my-reference.bin
cmp target/my-v3/trace target/my-reference.bin
```

## 如何避开预验

[speculative.py](speculative.py) 在临时目录生成私有 Rust workspace。只编译候选导出器；正式 kernel、CLI、Cargo 依赖和 feature 均不改。生成后的源码内容决定可执行文件缓存键，源锚点不匹配就停止。临时构建可能提示新鲜性检查方法未使用。不得把这个派生 crate 链接回正式验证器。

保留解析、import、宏展开、项构造、假设计算、重写、规则形状、闭合与源目标检查、集合模式检查。移除一般定理 sort gate、量词显式域事务、MP 前件相等、deduct 成员存在和量词新鲜性检查。`assume` 和 `ax_false_elim` 尝试推断类型作为括号抽象提示，失败不据此拒绝。完全删除提示时 12 个脚本展开不同，部分候选被 GPU 正确拒绝；恢复这两处后整个批次字节一致。这是复用原有 elaborator 的探索，不是没有 Rust 或没有 CPU 工作。导出失败直接报告，不更换输入、不回退。

## 显式类型证据

[witness](witness/src/main.rs) 不依赖内核，为每个脚本构造局部类型 DAG。参数绑定单态，`= I K B C S Φ` 的不同出现可以有不同实例；未约束变量可选定 Prop。按需要实例化并缓存，避免把共享语法展开成完整树。每份 `sorts` 记录为小端 u32：

1. `ntypes nw`，接 `ntypes` 对 `(from,to)`。0/1/2 是 Prop/Nat/Set，占位 `(0,0)`；其余为指向两个更早类型的箭头。
2. `nw` 行 `(local_term,type,fn_witness,arg_witness)`。原子的两个子引用为 `u32::MAX`，应用的两个引用必须更早。
3. 每步一个根证据编号。步数取自对应 `trace` 记录。

[typed.cuh](typed.cuh) 独立检查类型拓扑、常量签名、参数单态、逐次应用的函数域和值域、每步根为对应的 Prop、四种量词规则在实际出现位置的个体域。没有依赖 CPU 报告的 sort 布尔值。主机生成器可能先发现无解并停止；GPU 仍检查提供给它的每条证据。推理和公理形状沿用 [V2](CORPUS.md)。

## 共享不变量

[arena.hpp](arena.hpp) 只对同一理论下无参数的语法项跨脚本去重。主机从局部较早子项导出全局编号和 owner，不接受生产者指定全局指针。键是 `(theory, owner, tag, a, b)`；哈希只加速查找，完整比较决定相等。含参数的所有祖先带脚本 owner；同名参数、作用域和导入参数不能跨脚本合并。语法项可共享不等于多态类型实例可共享。类型、证据、步骤、假设、根始终局部；重新编号后重排假设集合。GPU 复查作用域传播、可见性和拓扑。每次运行仅建立一个只读批次，不跨批持有陈旧引用。`--no-share` 保留局部去重。

## 实测

RTX 5080，CUDA 12.8。全量 389 个脚本，676,272 步，35,138 个局部类型、1,178,889 条证据。`trace` 共 30,790,544 B，与已检查 V2 全库 `cmp` 相同；两种输入分别生成的 `sorts` 均为 21,851,528 B，亦逐字节一致。一次候选导出 3.146 s，类型生成 0.255 s。V2 历史 CPU 检查加导出 144.316 s，职责不同，不能据此声称可信验证速度提升。

| 同一证书 | arena 项数 | 图上传字节 | 主机合并 | 图含上传 | 图驻留 |
|---|---:|---:|---:|---:|---:|
| 不共享 | 1,144,598 | 66,534,584 | 651.7 ms | 1.566 ms | 0.281 ms |
| 共享 | 1,082,824 | 65,048,144 | 655.6 ms | 1.522 ms | 0.251 ms |

GPU 为两次预热后 51 轮墙钟中位数，含清空错误、回传和同步，不含主机构建、首次分配和捕获。合并是单次观测。共享确定节省 61,774 项（5.4%）和约 2.2% 批次字节，不能把单次计时差当稳定加速。显式类型和作用域元数据使整批仍大于 V2。更值得优化的是生产端直接构造持久批次和局部引用，而非放松参数隔离。

## 证据与限制

自检核对错误 MP 的真实父边、错误前件和闭合目标，候选导出和类型生成成功，GPU 拒绝第 3 步。另测 ill-sorted 候选在生成证据时失败、篡改类型/子证据/根、同一参数追加冲突类型、局部越界引用、跨理论与同名参数隔离。并发失败时报告抢先写入的一个错误，非保证最小行号。

原有可信边界不变。若把这里的结果直接当作定理，就必须信任主机装载与规范化、调度和结果路径、GPU 谓词及模板、编译工具链、CUDA 驱动与硬件；即便如此也还缺少独立声明/理论权限绑定、参数身份认证、集合分离和替换的模式证据、源码 rewrite 路径等。目标和理论来自同一候选；不能用自报目标确认外部命题。仅用于本地同版本数据，未加固恶意深度、资源耗尽或持久化格式。通过不意味着内核认证或已证明 soundness。
