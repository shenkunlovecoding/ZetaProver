# PA-Core 1.0

PA-Core 1.0 是 ZetaProver 的 Peano 算术核心库：`library/` 下 123 个模块、
145 个闭定理导出，全部由 trusted kernel 重放检查。完整清单（含每条定理的
display 命题、重放步数与经典标记）见 [pa-library.md](pa-library.md)，机器可读的
权威版本是 [library/catalog.json](../library/catalog.json)。

## 使用

库模块就是普通 `.zp` 文件，`import` 会重放并用 kernel 重新检查：

```text
import assoc = "../../library/nat/add/plus_assoc_universal.zp"

term x = (a b +)
ha = assume((a natp))
x_ax = ax_natp_plus(a, b)
x_mid = mp(@ha, @x_ax)
x_nat = mp(@hb, @x_mid)          -- natp(a+b)
first = inst(@assoc, $x)         -- ∀m. natp m → ...
all_y = mp(@x_nat, @first)       -- 之后继续 inst/mp 到具体项
```

- 整文件导入：`@NAME` 是模块结论，`@NAME::step` 是该模块的任一具名步骤；
- 参数化实例化：`import inj = ".../succ_injective.zp" (a := 0, b := (0 succ))`；
- 自由参数默认私有化（`param@NAME` atom），不会与调用者的同名 atom 冲突。

客户端示例在 `examples/library/`：复合项重排、多项式展开、序/减法互换、
正因子消去、强归纳、除法前的有界搜索等，每个都独立 import 而不复制证明体。

## 约定

**相对化量词。** 所有算术定理都在 guard 条件下全称化：

```text
∀ᴺx. P(x)  :=  ∀x. natp x → P(x)
∃ᴺx. P(x)  :=  ∃x. natp x ∧ P(x)
```

`Nat` sort 不等于 `natp x` 的证明，所以定理显式携带 `natp` 前提；`∀n.` 出现在
定理最外层、`natp` 在其内层。少数更强的无 guard 形式（如
`nat.basic.succ_ne_zero`、`nat.order.le_trans`、`nat.order.lt_succ_iff`）在
命题中直接可见，调用方无需额外 guard。

**接口形态。** 每条导出都是 `Γ = ∅` 的闭定理；双向结论保留 iff 包装，方向性
定理（如消去、反射）保留为蕴含。所有导出都在 catalog 中登记精确 RPN。

**命名。** `plus_*` / `mul_*` / `sub_*` 对应运算，`le_*` / `lt_*` 对应序，
`*_iff` 是双向定理，`*_left` / `*_right` 区分定向版本，`.step` 后缀表示模块的
次要导出。

**经典隔离。** 除 `library/logic/classical_*.zp` 外全部为构造性证明。经典模块
在文件首行声明 `classical`，未声明的文件导入它们会被执行器拒绝；catalog 对
每条记录的精确公理足迹做同样检查。

## A0–A8 覆盖

### A0 契约与基础设施

- 标准 PA → ZP 的翻译映射：[pa-translation.md](pa-translation.md)（后继、
  `+`/`*` 递归、guarded 归纳、相对化量词）。
- 构造性合取 `∧`：`ax_and_intro` / `ax_and_left` / `ax_and_right`，是逻辑规则
  而非算术公理，用于 `∃ᴺx. P(x)` 的 `natp` 见证。
- catalog：`library/catalog.json` 由 `tools/build_pa_catalog.py` 重放生成；
  `tools/verify_pa_catalog.py` 重新核对每条 RPN、空假设集、输入摘要、精确
  primitive DAG 足迹与经典标记。

### A1 逻辑底座与自然数结构

- 蕴含：`logic.imp_identity`、`logic.imp_composition`、
  `logic.imp_permutation`、`logic.imp_contraction`、
  `logic.contraposition`。
- 合取：`logic.and_comm`、`logic.and_assoc`、`logic.and_idempotent`。
- 析取：`logic.or_comm`、`logic.or_assoc`、`logic.not_or_iff_and_not`。
- 量词：`logic.not_exists_forall_not`、`logic.not_exists_iff_forall_not`、
  `logic.guarded_not_exists_iff`。
- 后继：`nat.basic.succ_ne_zero`、`nat.basic.succ_ne_zero.zero_ne_succ`、
  `nat.basic.succ_injective`。
- 分类与前驱：`nat.basic.nat_cases`、`nat.basic.nat_cases_guarded`、
  `nat.basic.nonzero_predecessor`、`nat.basic.predecessor_unique`。
- `natp` 闭包与反演是 kernel schema：`ax_natp_succ`、`ax_natp_plus`、
  `ax_natp_mul`、`ax_natp_sub`、`ax_natp_succ_inv`、`ax_natp_plus_inv`。

### A2 加法基础

`nat.add.plus_eq_zero.left_zero`、`nat.add.plus_eq_zero.right_zero`、
`nat.add.plus_right_recursion.plus_zero_right`、`nat.add.plus_right_recursion`、
`nat.add.left_succ_plus`、`nat.add.plus_comm`、`nat.add.plus_swap`、
`nat.add.plus_assoc_induct_c`、`nat.add.plus_assoc_succ`、
`nat.add.plus_assoc_zero`、`nat.add.plus_assoc_universal`、
`nat.add.plus_cancel`（右消去）、`nat.add.plus_cancel.right_cancel`、
`nat.add.plus_eq_self`、`nat.add.plus_eq_right`、
`nat.add.plus_eq_zero_iff`，以及零和模块 `nat.add.plus_eq_zero`
（联合构造）连同两个投影 `nat.add.plus_eq_zero.left_zero` /
`nat.add.plus_eq_zero.right_zero`。

### A3 线性序与算术可判定性

- 边界：`nat.order.le_zero_iff`、`nat.order.zero_lt_iff`、
  `nat.order.positive_ne_zero`。
- 后继桥：`nat.order.succ_le_iff`、`nat.order.lt_succ_iff`
  （`a < succ b ↔ a ≤ b`）、`nat.order.lt_succ_iff.lt_iff_succ_le`
  （`a < b ↔ succ a ≤ b`）。
- 严格序：`nat.order.lt_irrefl`、`nat.order.lt_asym`、`nat.order.lt_trans`
  （含 `le_lt_trans` / `lt_le_trans`）、`nat.order.le_trans`。
- 全序与三歧：`nat.order.le_total`、`nat.order.trichotomy`、
  `nat.order.trichotomy_exclusive`（`strict_exclusive`、
  `eq_excludes_lt`、`eq_excludes_gt`）。
- 分解与否定比较：`nat.order.le_iff_lt_or_eq`、`nat.order.not_lt_iff_le`、
  `nat.order.not_le_iff_lt`。
- 可判定性：`nat.order.eq_decidable`、`nat.order.order_decidable`
  （`<` 可判定）、`nat.order.order_decidable.le_decidable`（`≤` 可判定）。
- 加法序：`nat.order.plus_le_cancel_iff`、
  `nat.order.plus_lt_cancel_iff`、`nat.order.plus_lt_plus`、
  `nat.order.plus_eq_le`、`nat.order.le_self_plus`。
- 见证刻画：`nat.order.le_exists_add`、
  `nat.order.le_exists_add_guarded`、`nat.order.lt_exists_add_guarded`。

全部构造性，不使用 `ax_lem`。

### A4 截断减法

`nat.sub.sub_add`、`nat.sub.sub_le_self`、`nat.sub.sub_eq_zero_iff`、
`nat.sub.sub_positive_iff`、`nat.sub.plus_sub_cancel`、
`nat.sub.plus_sub_cancel_left`、`nat.sub.sub_add_recover_right`、
`nat.sub.sub_sub_add`、`nat.sub.sub_add_common`、
`nat.sub.sub_eq_iff_add`、`nat.sub.sub_le_iff`、
`nat.sub.sub_monotone`（`minuend_monotone` / `subtrahend_antitone`）。

减法一律是截断减法；恢复式 `(a-b)+b=a` 只在 `b ≤ a` 下成立，无条件版本不导出。

### A5 交换半环

`nat.mul.zero_mul`、`nat.mul.left_succ_mul`、`nat.mul.mul_comm`、
`nat.mul.mul_distrib_right`、`nat.mul.mul_distrib_left`、
`nat.mul.mul_assoc`、`nat.mul.mul_square_expand`，小常数模块
`nat.mul.mul_small_constants`（`two_mul`，另有 `.mul_one` / `.one_mul` /
`.mul_two` 三个导出），以及早期模块 `nat.mul.mul_one` / `nat.mul.mul_two`。

乘法的三条 kernel 公理之外没有新增算术公理：`ax_mul_0`、`ax_mul_succ`、
`ax_natp_mul`。

### A6 乘法序、消去与零因子

- 零积：`nat.mul.zero_product`、`nat.mul.zero_product_converse`、
  `nat.mul.zero_product_iff`。
- 非零/正积：`nat.mul.nonzero_product`（`nonzero_left`、`product_nonzero`）、
  `nat.mul.positive_product`（`positive_left`、`positive_product`）。
- 弱单调：`nat.mul.mul_le_mul`、`nat.mul.mul_le_mul_left`。
- 正因子下严格单调与反射：`nat.mul.mul_lt_pos`、`nat.mul.mul_lt_pos_left`、
  `nat.mul.mul_le_reflect_pos_left`、`nat.mul.mul_lt_reflect_pos_left`、
  `nat.mul.mul_order_reflect_pos_right`（`weak_right`）。
- 非零因子消去：`nat.mul.mul_cancel_nonzero_left`、`nat.mul.mul_cancel_nonzero_right`。
- 单位因子：`nat.mul.mul_eq_one_iff`、`nat.mul.mul_eq_one_left`。
- 对减法分配：`nat.mul.mul_sub_distrib_left`、`nat.mul.mul_sub_distrib_right`。

`c = 0` 是不能消去的边界，`examples/library/mul_cancel_zero_boundary.zp` 固化
该反例。

### A7 归纳变式与有限搜索

- 归纳：`nat.induction.strong_induction`、`nat.induction.double_induction`、
  `nat.induction.double_rows`、`nat.induction.offset_induction`、
  `nat.induction.interval_induction`、
  `nat.induction.interval_induction_global_step`。
- 有界量词：`nat.induction.bounded_forall_empty`、
  `nat.induction.bounded_forall_succ`、`nat.induction.bounded_exists_empty`、
  `nat.induction.bounded_exists_succ`、`nat.induction.succ_bound_split`、
  `nat.induction.bounded_prefix`、`nat.induction.bounded_prefix_closed_split`。
- 搜索与最小元：`nat.induction.bounded_search`（可判定谓词的有界搜索）、
  `nat.induction.decidable_least`（可判定谓词存在最小元）。
- 有限下降：`nat.induction.finite_descent_two`、
  `nat.induction.finite_descent_sub`。

谓词是 import 参数（schema），不是高阶量词；任意谓词的最小数原理在 A8 经典层。

### A8 经典接口与 PA 翻译

经典导出（全部在声明 `classical` 的模块中，脚印含 `ax_lem`）：

- `logic.classical_contradiction`：`¬¬p → p`；
- `logic.classical_contrapositive`：`(¬q → ¬p) → (p → q)`；
- `logic.classical_imp_or_iff`：`(p → q) ↔ (¬p ∨ q)`；
- `logic.classical_not_and_iff_or_not`：`¬(p ∧ q) ↔ (¬p ∨ ¬q)`；
- `logic.classical_guarded_not_forall_iff`：`¬∀ᴺx. P(x) ↔ ∃ᴺx. ¬P(x)`；
- `logic.classical_least_number`：任意谓词的最小数原理。

标准 PA 的后继、加乘递归与归纳 schema 的翻译映射在
[pa-translation.md](pa-translation.md)。该文档描述翻译，不构成对整个 ZP 系统
相对 PA 的保守性证明；保守性是独立的元理论任务。

## 验证

```console
cargo test                          # kernel / syntax / CLI 单元与集成测试
python3 tools/verify_pa_catalog.py  # 145 条导出逐条重放
python3 tools/replay_all.py         # library/ 与 examples/ 共 289 个脚本
```

catalog 条目记录 `steps`（该模块的重放步数）、`input_sha256`、
`dependency_sha256`（递归 import 的摘要映射）和 `exact_dag`（导出步骤的
primitive 祖先数与公理集合）。`classical` 由该足迹是否含 `ax_lem` 导出，
不靠人工标注。

## 不在范围内

- 初等数论（整除、带余除法、gcd、素数、有限编码）属于 PA-NumberTheory 1.0，
  见 [pa-library-plan.md](pa-library-plan.md)。
- 高阶量词、函数外延性、η 等价、任意递归定义的函数符号。
- 跨进程证明证书缓存、并行检查。
- 单进程内的 GVN 与 session 复用已实现（`--gvn`、`zetaprover batch`，
  见 [gvn.md](gvn.md)）；跨进程仍然没有证书缓存。
