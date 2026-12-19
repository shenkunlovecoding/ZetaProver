# ZetaProver — 仓库状态与协作约定

## 项目定位

本仓库开发一种面向 AI 生成的全新 Native 形式化证明器。核心取向是抛弃
Lean / Gentzen 风格：

- Hilbert-style：证明是公理与推理规则的显式应用；
- 没有 tactic state、goal stack 或可变 context；
- 证明是扁平的 SSA 风格依赖 DAG；
- 命题是 RPN 应用树，最终以 RPN 为权威表示；
- kernel 中没有 binder 语法，全称量化用 point-free combinator 表达；
- 小可信内核；parser、display、script executor、CLI 全部不可信。

## 当前版本与状态

- 当前版本见 `Cargo.toml` 的 workspace.package.version。数学库 M2 起独立放入 `library/math/<scope>`，对应同路径 `examples/math/<scope>` 客户端。增改时先读 `docs/math.md`，用 `python3 tools/build_math_catalog.py <scope>` 单模式验收并生成索引；版本和各阶段结果见 `GOAL.md`。日常只运行 `python3 tools/replay_all.py <路径>`，仅会话回归时显式 `--all-modes`。
- 数学库 M0：跨模块定义见 `docs/m0-definitions.md`，`specialize` 和局部见证见 `docs/m0-macros.md`。按 RPN 检索用 `python3 tools/search_library.py --help`。版本或前端变化后重建各独立 catalog 的 toolchain 指纹。
- 数学库 M1：`library/foundation/` 是独立的 ZF 逻辑库，37 模块、127 个闭导出。增改时同步 `examples/foundation/` 同名客户端，运行 `python3 tools/build_foundation_catalog.py` 后加 `--verify` 校验；不要手改生成的索引 `docs/foundation-library.md`。
- 数学库 M4：`library/math/order/` 是独立的 ZF 序与商库，20 模块、222 个闭导出（poset 8 模块 139 导出，quotient 12 模块 83 导出），客户端在 `examples/math/order/`。重新生成依次运行 `python3 tools/math_order.py`、`python3 tools/math_quotient.py`、`python3 tools/math_lift_graph.py`，再用 `python3 tools/build_math_catalog.py order` 发布；`docs/math-order.md` 是生成索引，勿手改。`examples/math/quotient_member.zp` 是额外的组合客户端。
- 当前分支以 `git branch --show-current` 为准。保留 `zetaprover inline <FILE> [-o <OUTFILE>]` 导出无 import 脚本。
- ZFC Z0 已实现：`Theory::{Pa,Zf,Zfc}`、`Kernel::with_theory`/`Kernel::theory`、`Session::with_theory`、`Ty::Set`、`∈ : Set → Set → Prop`、脚本头 `theory pa|zf|zfc`（缺省 PA）、量词域随理论切换（PA=Nat，ZF/ZFC=Set）、集合模式禁用算术/`Φ` 并在内核显式约束量词参数/见证的域、导入理论权限表与缓存键、集合脚本 JSON 的 `theory`/`used_axioms`。
- ZFC Z1 已实现：固定组合子模板的 `ax_ext(a,b)`、`ax_empty()`、`ax_pair(a,b)`（仅 ZF/ZFC；PA 直接调用被内核拒绝），以及 `library/set/` 下的外延/空集/配对/单集/子集定理与 `examples/set/` 独立客户端。
- ZFC Z2 已实现：`ax_sep(a,P)` 与 `ax_repl(a,R)`，带可信一阶模式检查器（`crates/zeta-core/src/mode.rs`：受控 I/K/B/C/S 头归约、公式白名单、新鲜内部 Set 原子、节点/归约预算、专用错误、单次 sort 事务回滚）；`library/set/` 新增交集存在、Russell 无全集、Pair 存在唯一与单集像替换，`examples/set/` 增加对应客户端。
- ZFC Z3 已实现：固定模板 `ax_union(a)`、`ax_power(a)`、`ax_infinity()`、`ax_foundation(a)`（仅 ZF/ZFC，PA 拒绝）；`library/set/` 新增二元并、幂集自身成员、正则与 `∀x x∉x`、无穷归纳集、ω 存在/归纳/最小/唯一/独立及基于再次分离的归纳原理，`examples/set/` 增加对应客户端。
- ZFC Z4 已实现：仅 ZFC 的 `ax_choice(f)`（内核 `require_zfc` 拒绝 PA/ZF，规则表仅 ZFC，导入权限禁止 ZF 导入 ZFC 选择证明）；`library/set/` 新增 Kuratowski 有序对与坐标唯一、幂集+分离的笛卡尔积、关系/函数/定义域/值域/满射、ZF 对角 Cantor 无满射、选择子与并集裁剪、标记两两不交纤维构造选择函数；ZF/ZFC 公理表齐全，但未声称 AC 独立性元定理。
- ZFC Z5 已实现：独立生成 `library/set/catalog.json` 与 `docs/set-library.md`，覆盖 23 个集合模块、39 个公开导出、10 条固定公理的正反例证据、理论/ZF-ZFC 标注、规范 RPN、保守公理清单、DAG/摘要、terms 与独立客户端；`tools/verify_set_catalog.py` 审核覆盖与证据，不改 PA 两个 catalog/scope。核心 Z0–Z4 状态 released，后续 ω 算术扩展标为 in-progress。
- PA-Core `library/` 仍是 123 模块、145 个闭导出、118 个独立客户端（`examples/library/`）；`library/catalog.json` 仅登记 PA-Core，`docs/pa-library.md` 为其生成索引。
- PA-NumberTheory 位于 `library/nat/number_theory/`，使用独立的 `library/nat/number_theory/catalog.json` 与 `docs/pa-number-theory.md`；B1 在当前工作树已验收，整体 catalog 必须保持 `in-progress`，直到 B0-B5 完成。
- 各版本里程碑（baseline、M1–M3、tooling、v0.10.0–v0.15.0 的规则扩展）记录在 `GOAL.md`。当前能力：

  | 层 | 内容 |
  |---|---|
  | 逻辑 | `mp` / `congr` / `rewrite*`、`assume` / `deduct` / `close`、`∧` / `∨`、`∀` / `∃`、`ax_lem`（opt-in） |
  | 理论 | `theory pa\|zf\|zfc`；PA 量词域 Nat，ZF/ZFC 量词域 Set 且启用 `∈`；集合模式默认古典；导入权限 PA→PA、ZF→ZF、ZFC→ZF/ZFC；Z1 ax_ext / ax_empty / ax_pair；Z2 模式检查 ax_sep / ax_repl；Z3 ax_union / ax_power / ax_infinity / ax_foundation；Z4 仅 ZFC 的 ax_choice |
  | 算术 | `+`、`*`、`-`、`≤`、`<` 的 Peano 公理与 `natp` 闭包 |
  | 宏 | `nat_ind`、`inst`、`generalize` / `generalize_as`、`normalize`、`unfold_pred` / `fold_pred`、`exists_intro` / `assume_exists` / `unfold_exists` / `deduct_hyp` / `ex_elim_infer`、`exfalso`、`weaken` 等，全部展开为 primitive step |
  | 库 | import 多定理导出、私有参数、导入时替换、单次运行缓存 |
  | 复用 | opt-in GVN（`--gvn`，值 = `(prop, hyps)`，按脚本隔离）；`zetaprover batch` 跨脚本复用 kernel 和解析后的源码，检查结果仅在根脚本内复用；replay world 让导入重放逐 term 确定 |
  | 验证 | `cargo test`、`tools/verify_pa_catalog.py`、`tools/replay_all.py`、`tools/verify_session.py`；math scope 用 `tools/build_math_catalog.py <scope> --verify` |

- v0.28.0 验证：420 项 Rust 测试、15 项 Python 测试与 clippy 通过，七个 catalog（145/31/39/127/256/283/222）通过，全库 661 脚本单批重放通过。
- `v0.17.0` 性能基线仍为 289 个原版脚本；新脚本与 Z0–Z5、M0–M4 工作树未重新测性能，不把该基线当作当前 661 脚本的数据。

## 架构

```text
crates/zeta-core/     可信内核：term arena、sort gate、Thm、hypothesis sets、
                      推理规则、公理 schema、Theory 与 Ty::Set、Z2 mode checker
crates/zeta-syntax/   不可信：term/script parser、display、macros、executor
crates/zeta-cli/      不可信：zetaprover 命令行与 JSON 输出
library/              PA-Core 1.0 算术库：逻辑、nat/{basic,add,order,sub,mul,induction}
library/catalog.json  PA-Core 公开接口清单（由 tools/build_pa_catalog.py 重放生成）
library/nat/number_theory/  PA-NumberTheory B0-B5 modules 与 scoped catalog
library/set/          ZFC Z1–Z4 集合论库（logic/or_idem、empty、pair、singleton、subset、separation/replacement、union/power/infinity/omega/foundation、ordered_pair/cartesian/relation/cantor/choice）+ catalog.json
examples/             已检查的 .zp 证明脚本与库客户端（examples/library/）
examples/set/          ZFC Z0–Z4 独立客户端（含通过 import 使用 library/set 定理的客户端）
library/math/{set,function,order}/  独立 ZF 数学 scope（M2–M4），各自 catalog.json 与 docs/math-<scope>.md
examples/math/{set,function,order}/ 同路径独立客户端
docs/set-library.md    由 catalog 生成的 ZFC 集合库定理索引（勿手改）
tools/                catalog 生成/校验、全量重放
docs/                 trust / design 文档与 PA 库文档（PA-Core 和 PA-NumberTheory 分开生成）
```

关键文件：

- `crates/zeta-core/src/kernel.rs` — `Thm`、`assume`/`deduct`/`close`、
  `mp`/`congr`/`rewrite`/`rewrite_at`/`forall_intro`、`fresh_atom`、
  `term_is_function`、`Theory` 与理论专属签名/量词域约束、全部公理构造器。
- `crates/zeta-core/src/term.rs` — term arena；`fresh_atom` 生成不可按名
  查找的内部绑定变量；`scoped_atom` 生成同名但身份独立的 import 作用域 atom。
- `crates/zeta-core/src/sort.rs` — 固定签名环境的 sort 重建；失败回滚。
- `crates/zeta-core/tests/induction.rs` — M3 的内核级参考证明。
- `crates/zeta-core/tests/arithmetic_closure.rs` — `ax_natp_plus` 的
  kernel 级形状测试。
- `crates/zeta-core/src/mode.rs` — Z2 可信一阶模式检查器：显式工作栈、
  受控 I/K/B/C/S 头归约、公式白名单、新鲜内部 Set 原子、预算与专用错误。
- `crates/zeta-core/tests/separation_replacement.rs` — Z2 模板精确 RPN、
  正反模式、K 擦除预扫描、预算、回滚与 GVN 测试。
- `crates/zeta-core/tests/zf_axioms.rs` — Z3 union/power/infinity/foundation
  模板精确 RPN、PA 拒绝与 sort 回滚测试。
- `crates/zeta-core/tests/choice.rs` — Z4 `ax_choice` 模板、仅 ZFC guard、
  PA/ZF 拒绝与 sort 回滚测试。
- `tools/build_set_catalog.py` / `tools/verify_set_catalog.py` — Z5 独立集合
  catalog 生成（回放全部 library/set 源、公开导出、证据、客户端）与审核。
- `crates/zeta-syntax/src/script.rs` — flat script 的解析、执行与 closed gate。
- `crates/zeta-syntax/src/macros.rs` — 不可信 derived-rule 宏，包括
  `unfold_pred` / `fold_pred` proof-producing normalizer、精确 existential
  predicate helpers、`generalize_as`，以及 `inst` / `generalize` / `normalize`。
- `crates/zeta-syntax/src/bracket.rs` — bracket abstraction（λ → I/K/B/C/S/Φ）。
- `crates/zeta-syntax/src/rules.rs` — 公开 rule/arity 表、理论支持表与导入权限表。
- `docs/design.md` — 参数、泛化、deduction、M3 归纳证明设计。
- `docs/trust.md` — trust model、逐条 soundness 论证、限制。
- `docs/pa-core.md` — PA-Core 1.0 的 A0–A8 覆盖与库约定。
- `docs/pa-library.md` / `docs/pa-number-theory.md` / `docs/set-library.md` — 由各自 catalog 生成的定理索引，不要手改。
- `tools/pa_catalog_scope.py` / `tools/verify_pa_catalog.py` / `tools/replay_all.py` — catalog scopes、发布验证和全量重放。

## 不可破坏的设计不变量

1. `Thm` 字段私有，只有 `zeta-core` 能构造；`zeta-core` 禁止 `unsafe`。
2. 每个进入 `Thm` 的命题都必须通过 `sort.rs` 的 sort gate。
3. 允许 open derivation（`assume`），但最终报告为定理前必须 `close`；
   `Thm::is_closed()` 为真才表示 `Γ = ∅`。
4. `mp` / `congr` / `rewrite*` 只能 union 或保留假设集，不能丢弃；
   `deduct` 才能移除一个指定假设；`forall_intro` 必须同时检查 predicate 与
   `Γ` 的 freshness。
5. 不允许引入 mutable context、goal stack、tactic state 或 Gentzen sequent。
6. 宏是不可信 elaboration：必须展开为 primitive kernel 调用，不能直接构造
   `Thm`；新增宏必须有与 primitive 展开逐 trace 对比的测试。
7. RPN 是权威表示；display 只用于阅读，不能反馈进 kernel。
8. kernel 中不引入 `term` / `unop` / `binop` 标签，也不引入 binder 语法。
9. `zeta-core` 保持无外部依赖、无 I/O、无线程。

## 常用命令

```console
cargo fmt --all
cargo test
cargo clippy --all-targets
cargo run -q -- check examples/zero_plus_universal.zp
cargo run -q -- check examples/zero_plus_universal.zp -v
cargo run -q -- check examples/zero_plus_universal.zp --json
cargo run -q -- check examples/zero_plus_universal_short.zp
cargo run -q -- check examples/library/plus_four_rearrange.zp
cargo run -q -- check examples/set/forall_exists_refl.zp
cargo run -q -- check examples/set/ex_elim_mem.zp --json
cargo run -q -- check library/set/intersection.zp            # ZFC Z2: separation -> intersection
cargo run -q -- check library/set/russell.zp                 # ZFC Z2: no universal set
cargo run -q -- check library/set/replacement_singleton.zp   # ZFC Z2: replacement -> singleton image
cargo run -q -- check library/set/union.zp                   # ZFC Z3: union
cargo run -q -- check library/set/power.zp                   # ZFC Z3: power set
cargo run -q -- check library/set/foundation.zp              # ZFC Z3: foundation/x∉x
cargo run -q -- check library/set/infinity.zp                # ZFC Z3: inductive sets
cargo run -q -- check library/set/omega.zp                   # ZFC Z3: ω construction
cargo run -q -- check library/set/cantor.zp                  # ZFC Z4: ZF Cantor theorem
cargo run -q -- check examples/set/choice_client.zp          # ZFC Z4: choice client (ax_choice)
cargo run -q -- check library/set/choice_function.zp         # ZFC Z4: tagged-fiber choice function
cargo run -q -- rules
cargo run -q -- rules --theory zf
cargo run -q -- check examples/library/mul_expand_four.zp --gvn
cargo run -q -- check examples/library/mul_expand_four.zp --gvn --gvn-report
cargo run -q -- batch --gvn $(find library examples -name '*.zp')
python3 tools/build_pa_catalog.py --scope pa-core
python3 tools/build_pa_catalog.py --scope pa-number-theory
python3 tools/verify_pa_catalog.py library/catalog.json
python3 tools/verify_pa_catalog.py library/nat/number_theory/catalog.json
python3 tools/build_set_catalog.py
python3 tools/verify_set_catalog.py library/set/catalog.json
python3 tools/replay_all.py
python3 tools/verify_session.py
```

当前 M3 的预期输出：

```text
✓ examples/zero_plus_universal.zp: 52 steps
  ⊢ ∀n. (natp(n) → ((0 + n) = n))
  rpn: ((→ natp (= (0 +) I Φ) Φ) ∀)

✓ examples/zero_plus_universal_short.zp: 47 steps
  ⊢ ∀n. (natp(n) → ((0 + n) = n))
  rpn: ((→ natp (= (0 +) I Φ) Φ) ∀)
```

## 提交纪律：每个里程碑自动提交

里程碑完成须同时满足：

1. 目标定理有可执行的 `.zp` 示例并检查通过；
2. 相关 kernel / script / CLI 测试通过；
3. `docs/trust.md`、`docs/design.md`、`SPEC.md`、`GOAL.md`、`README.md`
   与实现一致；
4. `cargo test` 通过，必要时 `cargo clippy --all-targets` clean。

满足后，**必须在本次工作中自动执行 `git commit`，不要等待用户再次提醒**。

具体要求：

- 提交前用 `git status --short` 检查，确认没有把 `target/`、临时文件、
  日志或未完成的实验带进提交；
- 一个里程碑对应一个 commit；提交信息写清目标定理与新增规则；
- 同一里程碑内的多个中间修复可以合并进该 commit，不做无意义拆分；
- 若仓库未初始化 git，或缺少 `user.name` / `user.email`，先做仓库局部
  配置再提交；
- 提交后报告 commit hash、分支和 `git status` 结果；
- 若验证失败或文档未同步，不得用“里程碑提交”掩盖，先修复再提交。

## 新增规则 / 公理时的检查清单

1. 在 `zeta-core` 实现并做 sort check；失败必须回滚 sort bindings。
2. 若是公理，加入 `Consts`（如需新常量）与 `sort.rs` 的 `atom_type`。
3. 若是 bracket abstraction 新规则，更新 `crates/zeta-syntax/src/bracket.rs`，
   并保持“结果不含绑定变量”的检查。
4. 更新 `crates/zeta-syntax/src/rules.rs` 的 `AXIOMS` /
   `INFERENCE_RULES` / `MACROS` 及 arity。
5. 在 `script.rs` 增加 `Call` 变体、parser 分支、executor 分派。
6. 增加 kernel 级测试、script 级测试、CLI/rules 测试；宏必须验证
   展开后的 primitive trace 或最终命题。
7. 若改变 `Thm` / trust boundary / 证明格式，同步更新
   `docs/trust.md`、`docs/design.md`、`SPEC.md`、`GOAL.md`、`README.md`。
8. 里程碑完成时更新 `Cargo.toml` 版本与本文件的状态段，并按上面的
   “提交纪律”自动执行 `git commit`。

## 当前限制与下一步

已知限制：

- 否定定义为 `P → False`；PA 的经典排中律 `ax_lem` 仍需 `classical` opt-in，默认构造性；ZF/ZFC 脚本默认允许经典逻辑（显式 `classical` 冗余）。执行器门控是策略，不是内核限制；
- `∀` / `∃` 的个体域由内核理论固定：PA 为 Nat，ZF/ZFC 为 Set；没有高阶量化、多类量词或 sorts 扩展；Z5 的 ZF/ZFC 公理表齐全（choice 仅 ZFC）并已发布独立集合 catalog/索引，但未证明 AC 独立性元定理，也未做 ω 上的 PA 解释；catalog 的 extension_status 仍为 in-progress；
- 深层 display 超过 128 层或 20000 节点时输出结构表示，不解释量词；
  其他 parser/kernel/normalizer 的全局资源上限尚未保证；
- η 化简依赖只读 sort 查询；未知 sort 的参数的 `B M I` 不会自动简化；
- import 是 source replay：只有单进程缓存，没有跨进程证明证书或独立索引；
  被导入文件的最后一步必须 closed（中间 open 步骤可以被调用者 `deduct`）；
- `rewrite` 只替换第一个 root-first、left-to-right occurrence；
- 顺序检查，没有并行；GVN 是 opt-in 且值表按脚本隔离（elaboration 的 η 化简
  依赖 sort 状态），跨脚本不复用检查过的定理，跨进程仍无证书缓存；
- proof compression（把重复子推导抽成 lemma）尚未实现，`--gvn --gvn-report`
  只给出候选。

建议下一步（按优先级）：

1. ZFC 后续延伸：在已发布的集合库/索引上做 ω 上递归定理、加乘、顺序与 PA 解释（Z5 核心路线已完成）；保持 `library/set/catalog.json` 与 `docs/set-library.md` 由工具重新生成，勿手改；
2. PA-NumberTheory 1.0：整除、奇偶、同余、带余除法、gcd/lcm、素数、有限编码
   （计划见 `docs/pa-library-plan.md`）；
3. 跨进程证明证书 / 信任缓存（olean 风格），以及把重复子推导抽成 lemma
   （GVN 的值编号与候选报告已在 v0.17.0 落地）；
4. 依赖 DAG 的并行检查；
5. 稳定 JSON schema（含 `hypotheses`、`proof_dag`、`theory` 与 `used_axioms` 字段）。
