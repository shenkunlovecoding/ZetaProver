# PA 库建设计划

分两次发布：

- **PA-Core 1.0（已完成，v0.16.0）**：逻辑接口、自然数结构、加法、乘法、线性序、
  截断减法、归纳变式与经典量词工具。覆盖见 [pa-core.md](pa-core.md)，定理清单见
  [pa-library.md](pa-library.md)。
- **PA-NumberTheory 1.0**：整除、奇偶、带余除法、同余、gcd/lcm、素数及有限编码。
- 幂、阶乘、有限和积与唯一分解列为 B6 增强，不阻塞数论发布。

## 1. 设计约束

库在既有 kernel 之上构建，不改动证明模型：

- Hilbert 显式推导、不可变假设集 `Γ`、扁平 SSA 依赖 DAG、RPN 权威表示；
- 不引入 tactic state、goal stack、mutable context 或 Gentzen sequent；
- 算术目标不新增公理。库建设期间 kernel 唯一的逻辑扩展是构造性合取 `∧`；
- 自动化工具只产生 kernel 可重放的 primitive 调用，不绕过 `Thm` 构造约束；
- 公开定理都是 `Γ = ∅` 的闭定理，量词与 guard 显式；
- 经典定理物理隔离在声明 `classical` 的模块中，构造性子集保持可 `grep` 审计。

PA 与 ZP 的对应关系见 [pa-translation.md](pa-translation.md)：`Nat` sort 不等于
`natp x` 的证明，算术定理用相对化量词

```text
∀ᴺx. P(x)  :=  ∀x. natp x → P(x)
∃ᴺx. P(x)  :=  ∃x. natp x ∧ P(x)
```

谓词通过 import 参数替换使用，不伪装为高阶量词。

## 2. 库结构与接口

```text
library/
  logic/                    命题逻辑、量词、经典层
  nat/{basic,add,order,sub,mul,induction}/
                            PA-Core 算术库
  catalog.json              仅 PA-Core 1.0（A0-A8）公开接口
  nat/number_theory/         PA-NumberTheory 源码与独立 catalog
    catalog.json            NumberTheory 接口（B5 前标记 in-progress）
examples/library/           独立客户端：只 import，不复制证明体

docs/pa-library.md          PA-Core 定理索引，由 catalog 生成
docs/pa-number-theory.md    NumberTheory 定理索引，由 catalog 生成
```

- 一个文件是一个模块，模块结论是 `@NAME`，其余具名步骤是 `@NAME::step`；
- 参数化模块通过 `import NAME = "..." (param := term)` 实例化，替换在调用者作用域
  elaborate，被导入文件的自由参数默认私有化；
- `library/catalog.json` 只登记 PA-Core A0-A8；`library/nat/number_theory/catalog.json` 只登记 NumberTheory。两份 catalog 分别记录公开导出的精确命题、RPN、重放步数、输入摘要与 primitive 依赖足迹，由 `tools/build_pa_catalog.py` 的 scope 选项生成、`tools/verify_pa_catalog.py <catalog>` 校验；
- 命名沿用 `plus_*` / `mul_*` / `sub_*` / `le_*` / `lt_*`，双向结论用 `*_iff`，
  定向版本用 `*_left` / `*_right`，模块次要导出用 `.step` 后缀。

每个阶段完成的标准：目标族有闭定理导出并进入所属 catalog；至少一个独立客户端在复合项
或 schema 实例上使用它；`cargo test` 与对应 catalog verifier 通过。NumberTheory catalog
在 B0-B5 全部完成前保持 `in-progress`，不得标为 PA-NumberTheory 1.0 released。

## 3. PA-Core 1.0（已完成）

A0 语义与登记、A1 逻辑与自然数结构、A2 加法、A3 线性序与可判定性、A4 截断减法、
A5 交换半环、A6 乘法序与消去、A7 归纳变式与有限搜索、A8 经典接口。覆盖明细与
定理 id 见 [pa-core.md](pa-core.md)。

## 4. PA-NumberTheory 1.0

### B0 关系定义与见证接口

确定有界量词、`∃!` 与关系定义的表示，见证必须携带 `natp`。采用以下展开约定（均为 surface term，不新增 kernel 符号）：

```text
∃ᴺx. P(x)       := ∃x. natp(x) ∧ P(x)
∃ᴺx≤b. P(x)     := ∃x. natp(x) ∧ (x ≤ b ∧ P(x))
∃!ᴺx. P(x)      := ∃x. natp(x) ∧ (P(x) ∧ ∀y. natp(y) → (P(y) → y=x))
```

优先证明关系的存在与唯一，而不是把 `div`/`mod`/`gcd` 函数符号和无证据递归公理加入 kernel。数论关系在 `.zp` 模块内以 lambda term 定义，catalog 登记其展开后的权威命题；display 不参与可信判断。

### B1 整除、奇偶、同余

`a | b := ∃ᴺk. b = a*k`。

目标：自反、传递、单位与零边界、相互整除推出相等、加乘相容、带大小条件的减法
闭包；奇偶分类与互斥、后继切换、加乘奇偶表。

同余用不依赖整数的定义，如 `∃ᴺu,v. a + m*u = b + m*v`，证明等价关系与加乘相容；
`m = 0` 退化为相等。截断差不能无条件用于整除或同余定义。

当前工作树已交付本节列出的 B1 目标：整除自反/传递/加法/乘法/边界/反对称/有条件减法；奇偶分类/互斥/后继切换/加法与乘法表；同余等价关系/加法与乘法相容/模零刻画。对应 modules 与 compound clients 已登记在独立 scoped catalog。NumberTheory catalog 仍保持 `in-progress`，不得在 B0-B5 全部完成前标为 released。

### B2 带余除法

`DivRem(a,b,q,r) := a = b*q + r ∧ r < b`。

目标：`∀ᴺb. 0 < b → ∀ᴺa. ∃ᴺq. ∃ᴺr. DivRem(a,b,q,r)`，并证明任意两组满足相同
`a,b` 的 `natp(q), natp(r)` 余数分解联合唯一；余数界、`a < b`、`b = 1`、被除数加 `b`
的递推、整除与余数为零等价。

对 `a` 归纳维护 `q, r`；分支比较 `succ r < b` 与 `succ r = b`，分别增长余数或
增长商并清零余数。唯一性用商的三歧；严格商分支通过后继商与弱乘法单调得到进位边界，
再结合余数界排除冲突。仅有严格乘法单调不足以覆盖商恰差一的边界。

`b = 0` 不适用该存在定理；以后若引入总函数 div/mod，另行规定零除约定。

### B3 gcd/lcm 与 Euclid

gcd 关系：`Gcd(a,b,d) := (d|a ∧ d|b) ∧ ∀ᴺc. ((c|a ∧ c|b) → c|d)`。目标包括存在唯一、对称、零边界、余数不变性和互素基础。

先完成 B1 的有条件整除减法闭包与 `divides_antisym`。对 `DivRem(a,b,q,r)`，证明公因数等价：`c|a ∧ c|b ↔ c|b ∧ c|r`；正向从 `a=b*q+r` 得 `b*q≤a`，用乘法/减法闭包推出 `c|r`，反向用乘法与加法闭包重建 `c|a`。随后以强归纳不变量 `G(b) := ∀ᴺa. ∃ᴺd. Gcd(a,b,d)` 构造 gcd：零边界取 `d=a`，正除数分支用 B2 的余数分解并在较小余数上应用强归纳。唯一性由 `divides_antisym` 得到；该不变量需要强归纳，普通的单点归纳不直接覆盖余数 `r<b`。

lcm 定义为公共倍数中的最小者：`CM(a,b,m) := a|m ∧ b|m`，`LCM(a,b,l) := CM(a,b,l) ∧ ∀ᴺm. (CM(a,b,m) → l≤m)`。用 A7 `decidable_least` 构造，非空见证取 `a*b`；候选可判定性依赖 `divides_decidable`。正除数情形由 B2 的“整除 iff 余数为零”和 `eq_decidable` 得到，零除数情形由 B1 `zero_divides_iff` 与 `eq_decidable` 得到。零边界单独整理，唯一性由最小性和序反对称推出。

`gcd(a,b)*lcm(a,b)=a*b` 不是 gcd 最大性与 lcm 最小性的直接推论；还需 exact quotient 与 Euclid/Bézout 因子引理（互素且两因子都整除某数时，其乘积整除该数），零输入另行处理。Bézout 是 B3 的独立先导子阶段：Nat 中用差式见证（如 `d+a*x=b*y` 或反向式），不能直接使用负系数；它也为 B4 的素数 Euclid 引理提供所需前提。

### B4 素数

`prime(p)`：`2 ≤ p` 且自然数因子只有 `1` 或 `p`。目标：`2`、`3` 为素数、素数
非零非单位、`n > 1` 有素因子、素数整除积的 Euclid 引理。

最小素因子用 A7 的最小元（或 `bounded_search`）；Euclid 引理依赖互素/Bézout，
不能从乘法消去直接跳到结论。

### B5 有限编码与数论发布

用 PA 公式中的关系表示有限序列，证明编码存在性、长度、取项与延长；不假设已有
List 或高阶量词。

具备有限乘积表示后，完成任意给定界之外有素数、有限素因子分解存在。必须交付编码
见证，不能只在元语言说“把所有小素数乘起来”。

### B6 后续增强

通过编码与存在唯一发展幂、阶乘、有限和积，再做幂法则、二项式、阶乘整除与唯一
分解；唯一分解需要表示因子多重集/排列。

若要做定义性函数扩展，另行设计保守性契约：先有总性与唯一性证明，再引入函数符号。

## 5. 阶段依赖

```text
A0 → A1 → A2 → A3 → A4
           └→ A5
A3,A4,A5 → A6
A3 + 逻辑接口 → A7
逻辑接口 → A8
A0–A8 → PA-Core 1.0

A2,A3,A5,A6 + B0 → B1
A3,A5,A6 + B0 → B2
B1(divides_sub, divides_antisym) + B2 → gcd remainder equivalence → gcd existence/uniqueness
B1(divides_decidable) + B2 + A7 → lcm minimum
B3 + Bézout/Euclid factor lemma → B4 prime Euclid lemma
B2,B3,B4 + finite encoding → B5 → PA-NumberTheory 1.0
B5 → B6
```

A4/A5 可以在接口稳定后并行，但同一模块同一时间只有一个 writer。

## 6. 工具边界

优先复用现有 macros/import。只有重复劳动真正成为瓶颈时才新增等式链、多参数
实例化、exists 新鲜参数管理、`natp` 闭包 helper、定向重写或半环规范化生成器；
这些工具必须产生 primitive 调用并保留 hypotheses 与依赖，不能把计算得到的相等
直接构造成 `Thm`。半环生成器依赖 A5，不能替代 A5 的证明。

暂不做跨进程 theorem cache、并行 kernel、通用 tactic engine、GVN 大改或包管理器。
先测量大证明（当前最大单模块 13534 primitive steps），再优化。import 深度上限
32，模块图保持浅层。
