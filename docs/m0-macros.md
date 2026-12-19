# M0：批量实例化与局部见证

三个宏均适用于 PA、ZF、ZFC。每次调用只命名最后一个结果；展开产生的每个原始步骤都经过内核，并可在 trace 和 proof DAG 中查看。

## `specialize(@thm, arg, ...)`

以 `@thm` 为起点，按从左至右的顺序处理至少一个参数。普通项（包括 `$term`）执行 `inst`，读取当前全称量词的谓词并归约实例；`@proof` 执行 `mp(@proof, @current)`，要求前提精确匹配。可以连续传项、连续传证明、交错传入或在中间停止。`rule_arity("specialize")` 的 2 是最小总参数数。错误指出失败的实参位置，起始定理算第 1 个参数。

例如有 `∀a. natp(a) → ∀b. natp(b) → P(a,b)` 时：

```text
r = specialize(@lemma, a, @ha, b, @hb)
```

等同于：

```text
i1 = inst(@lemma, a)
i2 = mp(@ha, @i1)
i3 = inst(@i2, b)
r = mp(@hb, @i3)
```

没有隐式搜索、跳过前提或自动插入 `normalize`。若传入的证明仍是折叠形式而实例已展开，先显式归约该证明。

## `witness(@exists, x)` 与 `finish_witness(@exists, x, @body)`

设 `@exists` 的命题为 `∃P`。用新原子 `x` 作局部见证，`witness` 先 `assume` 精确的 `P x`，然后用 `unfold_exists` 得到展开后的见证性质。假设集保留原来的 `P x`。可在多个分支共享这一结果。`finish_witness` 从 `@body` 推断结论 `Q`，以 `deduct` 消去原假设，再以 `ex_elim` 取得 `Q`。`@exists` 与该分支的其他假设按内核规则保留。若分支不依赖该实例、见证出现在结论或违反其他新鲜性条件，检查失败。

```text
z = ax_natp_0()
intro = ax_ex_intro(natp, 0)
e = mp(@z, @intro)
h = witness(@e, x)
again = ax_ex_intro(natp, x)
body = mp(@h, @again)
done = finish_witness(@e, x, @body)
check (natp ∃)
```

这里的局部性由假设依赖和 `ex_elim` 检查保证，不是词法作用域或可变见证栈。嵌套见证需显式选不同的原子；若内层依赖外层，先消去内层。没有从存在性获得全局常量，也不引入选择公理。唯一存在仍是 `∃x. P(x) ∧ ∀y. P(y) → y=x`（全称部分的蕴含在量词内），见证展开后可投影出唯一性证明，再用 `specialize` 比较其他候选对象。

[唯一空集示例](../examples/m0/unique_witness.zp) 从已证的存在唯一性取出局部空集 `e`，证明两个任意空集都等于 `e`，再消去 `e`。运行 `cargo run -q -- check examples/m0/unique_witness.zp`。运行 `cargo test -p zeta-syntax --test m0_macros` 可对照原始规则、命题、假设集和 DAG 父节点，并检查错误用法及 inline 重放。
