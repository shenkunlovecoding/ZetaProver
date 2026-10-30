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

- 版本：`v0.15.0`（Cargo workspace version）。
- 当前分支：`main`。
- 仓库首个提交包含从 baseline 到 M3 的全部代码与文档。
- 已完成的里程碑：

  | 里程碑 | 结论 | 产物 |
  |--------|------|------|
  | baseline | `0 + 0 = 0`、`succ 0 + 0 = succ 0` | `examples/plus_0_0.zp`、`examples/one_plus_0.zp` |
  | M1 | `∀n. natp n → natp n` | `examples/universal_identity.zp`，8 步 |
  | M2 | `∀n. natp n → n + 0 = n` | `examples/plus_zero_universal.zp` + primitive twin，21 步 |
  | M3 | `∀n. natp n → 0 + n = n` | `examples/zero_plus_universal.zp`，52 步 |
  | S abstraction | `∀n. n + n = n + n` | `examples/double_reflexivity.zp`，3 个源证明步骤 |
  | tooling | λ 表面语法 + bracket abstraction + `unfold_pred`/`fold_pred` | `examples/zero_plus_universal_short.zp`，18 个源步骤 / 47 个 primitive 步骤 |

- v0.4.0-v0.6.0 新增能力：
  - `λx. body` 表面语法；bracket abstraction 编译为 `I/K/B/C/S/Φ`；
  - `unfold_pred(@thm, p, x)` 把 `p x` 规范化为 combinator normal form；
  - `fold_pred(@thm, p, x)` 把 normal form 折回 `p x`；
  - 上述宏都是 untrusted elaboration，逐步展开为 primitive kernel calls；
  - normalizer 支持带额外参数的组合子前缀归约（`ax_*` + `congr`），
    不会把仍可归约的项当成 normal form；
  - η 化简先做只读函数 sort 查询；非法 `λx. 0 x` 会保留 `B 0 I` 并被
    sort gate 拒绝；
  - λ 绑定变量使用 `Kernel::fresh_atom` 的未注册 atom，自由变量不会与
    内部名字撞名；
  - 加法后继递归公理
    `ax_plus_succ(x,y) : natp x → natp y → x + succ y = succ (x + y)`；
  - Hilbert deduction：`assume(P)` / `deduct(@d,H)` / `close(d)`；
  - 每个 `Thm` 带显式、不可变的 hypothesis set `Γ`（kernel 内 intern 成 id）；
  - `mp` / `rewrite` / `rewrite_at` 合并前提的 `Γ`；
  - `forall_intro` 的 eigenvariable 条件扩展为 `x ∉ p` 且 `x ∉ Γ`；
  - 脚本结尾强制 closed（`Γ = ∅`），否则 fail-stop；
  - `--verbose` 和 `--json` 输出每步的 hypotheses；
  - derived macro `nat_ind(p, @base, @step)`。
- v0.5.0：`False : Prop`、`ax_false_elim(P) : False → P`；表面 `(P ¬)` 编译为
  `(P False →)`，bare `¬` 为 `(→ False C)`；矛盾与否定引入复用 `mp` / `deduct`。
- v0.6.0：多态 `S` + `ax_S`；支持 Nat/Prop/函数层复制和嵌套 λ；应用头通过
  `atom_term` 保留身份，Φ 优化只用于已推断出的 Nat→Prop；深层 display 迭代输出。
- v0.7.0：`import NAME = "path.zp"` 在同一 Kernel 中重放并检查外部脚本；
  导入 theorem 必须 closed，trace 以 `NAME::` / `import/` 保留审计信息，嵌套上限 32。
- v0.8.0：`exfalso(@false,P)` 将 `ax_false_elim` + `mp` 组合为 False
  elimination source macro；`deduct_mp` 将 imported lemma 的 `mp` +
  `deduct` 组合压缩为 source macro，trace 仍展开为两个 primitive steps。
- v0.8.0：`ax_succ_ne_zero()` 与 `ax_succ_injective(x,y)`，分别表达
  `¬(succ 0 = 0)` 与后继单射；`examples/succ_separation.zp` 可执行检查。
- v0.9.0：`ax_natp_plus(x,y)` 提供 `natp x → natp y → natp (x + y)`，为
  结合律/交换律在复合和式上的引理实例化提供 Nat 闭包；`compound_plus_zero.zp`
  已用该闭包完成复合和式引理及结合律 base/successor components。
- 完整结合律：`examples/plus_assoc_induct_c.zp`（111 primitive steps）通过
  `nat_ind` 对 c 归纳；`examples/plus_assoc_universal.zp`（161 steps）进一步
  泛化 a,b；`examples/plus_assoc_instantiated.zp`（221 steps）验证复合项实例化。
  本批不新增 kernel 公理或规则。`deduct2` 按 H1,H2 顺序执行两次 primitive deduct。
- v0.10.0：量化与序关系扩展。
  - `∃ : (Nat → Prop) → Prop` 作为 builtin；`ax_ex_intro(p,x) : p x → ∃p`；
    `ex_elim(p,x,q,@∃p,@(p x → q)) : q` 是 primitive inference rule，复用
    `forall_intro` 的 freshness 检查（x ∉ p、x ∉ q、x ∉ Γ）。
  - `ax_iff_intro(p,q) : (p→q) → (q→p) → (p = q)` 补齐命题等价引入；
    `iff_intro(@p→q,@q→p)` 宏展开为 `ax_iff_intro` + 两次 `mp`。
  - `≤` / `<` 作为 primitive `Nat → Nat → Prop` 关系，配套 10 条 Peano
    序公理（refl/zero/succ/trans/antisym/succ congruence/reflection/
    strict bridge/not-lt-zero）。
  - `≥` / `>` / `↔` 是零成本表面糖：`(a b ≥)` 直接 elaborate 为 `(b a ≤)`，
    `(a b >)` 为 `(b a <)`，`(p q ↔)` 为 `(p q =)`；kernel 无对应常量。
  - 可执行示例：`exists_zero.zp`、`exists_elim.zp`、`iff_intro.zp`、
    `order_basics.zp`、`order_sugar.zp`。
- v0.11.0：截断减法、∨ 与序 library 基础。
  - `- : Nat → Nat → Nat`，公理 `a - 0 = a`、`0 - b = 0`、
    `succ a - succ b = a - b`，以及 `natp` closure / predecessor / summand
    inversion（`ax_natp_sub`、`ax_natp_succ_inv`、`ax_natp_plus_inv`）。
  - `∨ : Prop → Prop → Prop` 与 intro/elim 三条公理。
  - `ax_imp_1 : p → (q → p)` 提供 weakening；`weaken(@thm, P)` 宏把
    checked `Q` 变成 vacuous `P → Q`，补上 primitive `deduct` 无法加入
    未使用假设的缺口。
  - 新 inference rule `congr_fun(@a_eq_b, f) : f a = f b`（在固定函数下
    提升等式），与既有 `congr` 互补。
  - 序补上加法 monotonicity / cancellation 四条公理。
  - 已证并作为可执行示例：`left_succ_plus.zp`（`succ a + b = succ (a+b)`）、
    `le_self_plus.zp`（`a ≤ a+k`）、`nat_cases.zp`（`b=0 ∨ ∃k. b=succ k`）、
    `sub_self.zp`（`a-a=0`）、`sub_add.zp`（`b≤a → b+(a-b)=a`）、
    `le_exists_add.zp`（`a≤b ↔ ∃k. a+k=b`）、`plus_eq_le.zp`（`a+k=b → a≤b`）、`order_more.zp`
    （monotonicity/cancellation）。
  - 尚未完成的证明：`a-b=0 ↔ a≤b`、`(a-b)-c = a-(b+c)`、
    trichotomy（`a<b ∨ a=b ∨ b<a`）；它们的证明计划已记录在
    `docs/design.md`。
- v0.12.0：point-free helper 宏与可读 `check`。内核规则与公理不变。
  - `inst(@∀p, x)`：从 `∀` 定理读出谓词 `p`，`ax_forall_inst` + `mp`，
    再把 `p x` 规范化为可读形式；调用者不再手写 `p`。
  - `generalize(x, @thm)`：`p := [x]thm`（bracket abstraction），用最短
    归约链证明 `p x = thm`，折回 `p x` 后 `forall_intro`；调用者不再手写
    点自由谓词。定理需保持 `p` 的应用形式（不要先 `normalize`），否则
    推断出的谓词会变成“代入后”的版本。
  - `normalize(@thm)`：一次收缩命题中所有 `I/K/B/C/S/Φ` redex。
  - `check` 支持可读 `λ` 目标：两边在新鲜参数上归一化后比较；不匹配仍拒绝。
  - 示例：`examples/point_free_helpers.zp`；`left_succ_plus.zp` 已改写为
    `inst` + `generalize` 写法（109 步，原 121 步）。
- v0.13.0：库式 import（多定理导出、参数作用域、导入时替换、单次运行缓存）。
  内核规则、公理与 sort 语义不变；只新增两个 untrusted 支撑 API
  （`Kernel::scoped_atom`、`Kernel::is_constant_name`）。
  - 一个文件就是库模块：`@NAME`（终定理）、`@NAME::step`（每个具名步骤，
    含 open 步骤）、嵌套导入结论、`$NAME::term`（该文件的 `term` 定义）、
    `$NAME::param`（私有参数）。
  - 自由参数私有化：导入文件的 `a` 变成 `a@NAME` 的独立 atom，不再把调用者的
    `a` 钉成 Nat/Prop；两个兄弟库可以用同名不同 sort 的 `a`。
  - `import NAME = "f.zp" (param := term, ...)`：在调用者作用域 elaborate
    实参后重放整文件，得到该实例的定理；未匹配任何自由参数的绑定被拒绝，
    保留常量不可绑定。它取代了 `*_imported.zp` / `*_instantiated.zp`
    这类手工特化文件（`succ_injective_zero_succ.zp` 已删除，
    `succ_cancel_imported.zp` 改用 `(x := 0, y := (0 succ))`）。
  - 单次运行内的 import 缓存：key = canonical path + 内容摘要 + 替换向量；
    菱形导入只检查一次，命中步骤在 trace 中标记 `import/cached/`。
    从不序列化 `Thm`，跨进程缓存被明确排除。
  - 新示例：`library_multi.zp`、`library_use.zp`、`library_param.zp`、
    `library_param_use.zp`。
- v0.14.0：原生乘法 `* : Nat → Nat → Nat`。内核新增三条公理，规则集与
  sort 语义其余部分不变。
  - `ax_mul_0(x) : x * 0 = 0`（无 guard，可先重写掉 `t * 0` 再补 `natp t`）；
  - `ax_mul_succ(x,y) : natp x → natp y → x * succ y = x + x * y`
    （右侧经 `ax_natp_plus` 留在 Nat 片段，使对第二因子归纳可走）；
  - `ax_natp_mul(x,y) : natp x → natp y → natp (x * y)`。
  - display 把 `*` 与 `+`/`-` 一样做成中缀；sort gate 拒绝非 Nat 参数。
  - 已证：`natp a → a * 1 = a`（`mul_one.zp`，36 步）、
    `natp a → a * 2 = a + a`（`mul_two.zp`，77 步；用
    `import one = "mul_one.zp" (a := a)` 复用，再 `inst` + `rewrite` 进
    `ax_mul_succ`），以及 `natp a → 0 * a = 0`（`zero_mul.zp`，76 步，
    `nat_ind` 归纳）。
  - 交换律、分配律、`a * (b+c) = a*b + a*c`、`(a-b)-c = a-(b+c)`、
    trichotomy 仍未证。
- v0.15.0：经典推理 opt-in。内核只加一条公理 `ax_lem(p) : p ∨ ¬p`；
  “是否经典”是执行器策略，不是内核规则。
  - 文件首行可声明 `classical`（大小写不敏感，必须是第一条语句，空行/注释可前置）。
  - 未声明时调用 `ax_lem` 直接报错；导入一个**实际用到了**经典公理的证明也报错
    （`imported proof ... depends on classical axioms`）。
  - 门控按“实际使用”而非“声明”：声明了 `classical` 但没用公理的文件仍可被
    构造性文件导入；经典性经 import 与 per-run cache 传递。
  - DNE（`¬¬p → p`）不是新公理，而是 `classical_dne.zp` 里由 `ax_lem` +
    `ax_or_elim` + `exfalso` 推出的 14 步定理；`classical_use.zp` 用
    `(p := (0 0 =))` 把它实例化到具体命题。
  - `rules` 输出给经典公理加 `[classical]` 标记；`is_classical_axiom` 是
    rules 表里的单一事实来源。经典步骤在 trace 里永远是显式 `ax_lem`，
    因此 `grep ax_lem examples/*.zp` 可逐定理审计（对应 Lean 的
    `#print axioms`）。
- 当前验证状态（v0.15.0）：默认栈 `cargo test` 242 passed，0 failed（含 doctest）；
  `cargo clippy --all-targets` clean；全部 48 个 examples 检查通过。

## 架构

```text
crates/zeta-core/     可信内核：term arena、sort gate、Thm、hypothesis sets、
                      推理规则、公理 schema
crates/zeta-syntax/   不可信：term/script parser、display、macros、executor
crates/zeta-cli/      不可信：zetaprover 命令行与 JSON 输出
examples/             已检查的 .zp 证明脚本
docs/                 trust / design 文档
```

关键文件：

- `crates/zeta-core/src/kernel.rs` — `Thm`、`assume`/`deduct`/`close`、
  `mp`/`congr`/`rewrite`/`rewrite_at`/`forall_intro`、`fresh_atom`、
  `term_is_function`、全部公理构造器。
- `crates/zeta-core/src/term.rs` — term arena；`fresh_atom` 生成不可按名
  查找的内部绑定变量；`scoped_atom` 生成同名但身份独立的 import 作用域 atom。
- `crates/zeta-core/src/sort.rs` — 固定签名环境的 sort 重建；失败回滚。
- `crates/zeta-core/tests/induction.rs` — M3 的内核级参考证明。
- `crates/zeta-core/tests/arithmetic_closure.rs` — `ax_natp_plus` 的
  kernel 级形状测试。
- `crates/zeta-syntax/src/script.rs` — flat script 的解析、执行与 closed gate。
- `crates/zeta-syntax/src/macros.rs` — 不可信 derived-rule 宏，包括
  `unfold_pred` / `fold_pred` 的 proof-producing normalizer（支持组合子前缀
  的额外参数，用 `congr` 补齐），以及 `inst` / `generalize` / `normalize`
  三个 point-free helper。
- `crates/zeta-syntax/src/bracket.rs` — bracket abstraction（λ → I/K/B/C/S/Φ）。
- `crates/zeta-syntax/src/rules.rs` — 公开 rule/arity 表（parser 与 CLI 共用）。
- `docs/design.md` — 参数、泛化、deduction、M3 归纳证明设计。
- `docs/trust.md` — trust model、逐条 soundness 论证、限制。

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
cargo run -q -- rules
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

- 否定定义为 `P → False`；经典排中律只有 opt-in 的 `ax_lem`，默认构造性；
  执行器门控是策略而非内核限制（自建 driver 仍可直接调用 `ax_lem`）；
- `∀` / `∃` 只量化 Nat 个体；没有高阶量化、多类量词或 sorts 扩展；
- `≤` / `<` 已有 refl/zero/succ/trans/antisym、successor congruence/reflection、
  strict bridge、加法 monotonicity/cancellation；还没有全序/三歧性证明，
  `le = ∃k. a+k=b` 已证但尚未与减法库完全打通；
- 深层 display 超过 128 层或 20000 节点时输出结构表示，不解释量词；
  其他 parser/kernel/normalizer 的全局资源上限尚未保证；
- η 化简依赖只读 sort 查询；未知 sort 的参数的 `B M I` 不会自动简化，
  这是保守行为；
- import 仍是 source replay：没有跨进程的证明证书缓存，也没有独立索引文件；
  被导入文件的最后一步必须 closed（中间 open 步骤可以被调用者 `deduct`）；
- 算术库已包含 M3、完整三变量加法结合律、`a ≤ a+k`、`b≤a → b+(a-b)=a`、
  `a≤b ↔ ∃k. a+k=b`、`a-a=0`、乘法及其 `a*1=a` / `a*2=a+a` / `0*a=0`；
  乘法交换律/分配律、`a-b=0 ↔ a≤b`、`(a-b)-c = a-(b+c)`、trichotomy
  尚未完成；
- `rewrite` 只替换第一个 root-first、left-to-right occurrence；
- 顺序检查，没有并行；没有 proof compression / GVN。

建议下一步（按优先级）：

1. Peano 引理库本体（交换律、分配律）——库机制已就绪；
2. 减法/序剩余目标：`a-b=0 ↔ a≤b`、`(a-b)-c = a-(b+c)`、trichotomy
   （证明计划见 `docs/design.md`）；
3. 通用函数项 display 与抽象工具易用性；
4. proof compression / GVN；
5. 依赖 DAG 的并行检查；
6. 稳定 JSON schema（含 `hypotheses` 字段）。
