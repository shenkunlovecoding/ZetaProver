# 用 Python 批量生成 ZetaProver 证明

在仓库根目录运行下面的 Python 代码。无需安装 Python 包；在 `tools/` 下直接执行的脚本中改用 `from zetaprover import ...`。

```python
from tools.zetaprover import theory, pair

@theory('zf')
def logic(p):
    with p.theorem('swap', pair('P', 'Q')) as t:
        h, = t.hyps
        a, b = p.split(h)
        t.show(p.conj(b, a))

logic().write('target/swap.zp', example='target/use_swap.zp')
```

```sh
cargo run -q -- batch target/swap.zp target/use_swap.zp
```

`swap` 的命题是 `(P ∧ Q) → (Q ∧ P)`。`@theory('pa' | 'zf' | 'zfc')` 把函数变成生成器：每次调用都创建新的 `Proof`，作为第一个实参传入，调用结果就是这份证明。`logic().source()` 只返回脚本文本。也可以直接 `p = Proof('zf')`。

## 嵌套作用域和批量生成

```python
from tools.zetaprover import theory, app, ex, pair

@theory('zf')
def project(p, side):
    left, right = app('P', 'x'), app('Q', 'x')
    with p.theorem('project', ex('x', pair(left, right))) as t:
        h, = t.hyps
        with p.witness(h, 'y') as w:
            body, = w.hyps
            w.show(p.exists(ex('x', (left, right)[side]), 'y', p.proj(body, side)))
        t.show(w.result)

for side in (0, 1):
    project(side).write(f'target/lib/project{side}.zp',
                        example=f'target/examples/project{side}.zp')
```

- `with p.theorem(name, A, B) as t` 依次产生假设 `a, b = t.hyps`；`t.show(h)` 指定结论。正常退出时先解除 B 再解除 A，导出 `A → (B → h.p)`。没有前提时要 `show` 最后一个未命名步骤。
- `with p.assuming(A, B) as s` 做相同的推导但不导出。退出后用 `s.result` 引用所得蕴含。`with p.witness(h, 'y') as w` 配对生成 `witness` 和 `finish_witness`，`w.hyps` 只有一个展开后的假设。见证名由调用方选取，不能从结论或其他假设逃逸。
- 每块必须 `show` 一次。异常不会发布该块，也不会回滚已追加的步骤；出错后重新调用生成器。块只负责生成显式步骤，不隐式收集假设、不维护目标栈。Python 变量不会因退出 `with` 自动消失。

## 常用写法

| 写法 | 含义 |
|---|---|
| `app('P', x)`、`mem(x, a)`、`eq(x, y)` | 一元应用、成员、相等 |
| `pair(A, B)`、`either(A, B)`、`imp(A, B)`、`neg(A)` | 合取、析取、蕴含、否定 |
| `all_('x', A)`、`ex('x', A)` | 全称和存在，字符串表示原子；不要把整段 RPN 当作可替换的原子 |
| `p.apply(h, 'x', a)` | 按顺序实例化全称、用证明 `a` 消去蕴含 |
| `p.assume(A)`、`p.intro(h, a, b)`、`p.gen('x', h)` | 显式假设、解除前提、泛化 |
| `p.iff(fwd, back)`、`p.via(iff, h)` | 双向蕴含合成等价、按匹配的一侧应用等价 |
| `p.step(eq('x', 'x'), 'ax_eq_refl', 'x')` | 直接调用原生规则；第一个参数是预期命题，不是证明 |
| `p.publish('name', h, *hyps)` | 手动命名最后一步并返回可复用的 `Fact` |

`Fact.p` 是预期命题，`Fact.ref` 是脚本引用。结构比较不会做 α/η 等价判断。`write(..., example=...)` 会按自由原子推断同名导入参数；使用内建常量或原生片段时可显式给 `params=['P', 'a']`。客户端复用每个导出并 `check` 最后一个命题。**只有原生检查器能判定证明是否成立**，包括 sort、freshness 和假设闭合。

实现见 [zetaprover.py](../tools/zetaprover.py)，实际的集合构造见 [math_image.py](../tools/math_image.py)。已有自定义公式表示的生成器可以只复用 [zp_proof.Script](../tools/zp_proof.py) 的步骤编号、命名和输出逻辑。
