# 当前状态

**PA-Core 1.0 已发布**（workspace `v0.16.0`）。`library/` 是完整的 PA 核心算术库：
123 个模块、145 个闭定理导出，全部由 kernel 重放检查。

## 验证

本地渠道，输入为当前工作树：

```console
cargo test                          # 269 passed
cargo clippy --all-targets          # clean
python3 tools/verify_pa_catalog.py  # 145 条 catalog 条目逐条重放
python3 tools/replay_all.py         # 289 个 .zp 脚本全部通过
```

`verify_pa_catalog.py` 对每条导出核对：精确 RPN、空假设集、源文件与递归 import
的 SHA-256、精确 primitive 依赖 DAG 公理足迹，以及构造性条目不得触及 `ax_lem`。
`replay_all.py` 覆盖 123 个库模块、118 个库客户端和 48 个历史示例。

## 库的范围

| 层 | 目录 | 主要内容 |
|---|---|---|
| 逻辑 | `library/logic/` | 蕴含、∧、∨、量词、逆否、De Morgan，6 条 `classical_*` 经典定理 |
| 自然数 | `library/nat/basic/` | 后继非零、后继单射、自然数分类、前驱存在与唯一 |
| 加法 | `library/nat/add/` | 零元、后继递归、交换、结合、四项重排、消去、零和判据 |
| 序 | `library/nat/order/` | 全序、三歧、互斥、传递、可判定性、加法单调与消去、`∃k` 见证 |
| 减法 | `library/nat/sub/` | 递归、恢复式、零判据、正差判据、连续减法、单调性、伴随 |
| 乘法 | `library/nat/mul/` | 交换半环、分配、结合、平方展开、序单调/反射、消去、零因子、单位因子 |
| 归纳 | `library/nat/induction/` | 强归纳、二重归纳、偏移/区间归纳、有界量词、有界搜索、最小元、有限下降 |

完整定理清单见 [docs/pa-library.md](docs/pa-library.md)（由 catalog 生成），
分层与 A0–A8 覆盖见 [docs/pa-core.md](docs/pa-core.md)。

kernel 在库建设期间只增加了一条逻辑规则集：构造性合取 `∧` 及
`ax_and_intro` / `ax_and_left` / `ax_and_right`。其余全部定理都是既有公理上的
导出结果；算术目标没有新增公理。

## 已知限制

- 量词只有 `Nat` 个体，没有高阶或多种类量词；
- β 归约只处理饱和的 `I/K/B/C/S/Φ` 前缀，没有 η 或函数外延性；
- import 是源码重放，只有单进程缓存（`zetaprover batch` 可跨脚本复用），
  没有跨进程证明证书；
- 步骤顺序检查，无并行；
- GVN 已实现但 opt-in（`--gvn`），且值表按脚本隔离（elaboration 依赖 sort 状态）；
- 跨脚本 amortization 靠 import cache：无替换导入可跨脚本复用（77% 的 import 边），
  带替换的每条都是新的特化。

## 下一步

PA-NumberTheory 1.0：B0 关系与见证接口 → B1 整除/奇偶/同余 → B2 带余除法 →
B3 gcd/lcm 与 Euclid → B4 素数 → B5 有限编码。计划见
[docs/pa-library-plan.md](docs/pa-library-plan.md)。
