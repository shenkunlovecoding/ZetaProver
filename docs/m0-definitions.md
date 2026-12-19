# M0：复用跨模块定义

`term` 是命名表达式，默认公开；`private term` 仅在当前模块内可引用。导入仍是普通的证明导入，模块必须有闭合的最终定理。无需新增常量、公理或内核规则。

例如模块 `membership.zp`：

```text
theory zf
private term Carrier = A
term In = λx. (x $Carrier ∈)
refl = ax_eq_refl($In)
```

客户端：

```text
theory zf
import left = "membership.zp" (A := X)
import right = "membership.zp" (A := Y)
term Both = λx. ((x $left::In) (x $right::In) ∧)
term Local = (z $Both)
refl = ax_eq_refl($Local)
check ($Local $Local =)
```

- `$left::In` 和 `$right::In` 使用各自的参数绑定，不是字符串替换。未绑定的参数保持原有模块作用域身份，调用方同名参数或 λ 绑定不会捕获它们。
- 在其他模块中导入此客户端为 `m` 后，可用 `$m::Both` 或 `$m::left::In`。`$left::Carrier` 不公开；同名自由参数也不会作为回退导出。`private` 只限制名字解析，不隐藏展开式，也不限制其他公开定义引用它。`term` 与 `private term` 共享局部名字空间，禁止重名。
- 普通证明步骤继续使用 `@left::refl` 等定理引用；`$` 只取项，不会产生证明。`term` 展开后仍是原有 RPN，函数应用的归约按需使用 `normalize` 等证明生成宏。

## 声明顺序

各 `term` 之间、各 `import` 之间分别保持原顺序。一开始按原行为优先处理本地项；遇到引用 `$m::...` 的定义（包括 λ 内）时，先按序完成直到 `m` 为止的导入，再继续处理本地项。剩余导入在证明步骤前完成。这样不含限定引用的旧脚本仍可在导入的参数中使用写在后面的本地定义。

推荐按依赖顺序写：先声明导入绑定要用的本地定义，再导入，再从导入项构造新定义。后续导入可以使用前面组合的结果。引用尚未建立的局部别名、循环依赖、未知或私有名称都报错，不会自动创建自由原子。

`inline` 与执行器共用声明顺序。展开时导入项改名为私有局部项，根模块保留自己的可见性。输出可独立复查最终证明，不承诺保留原 import 名字空间。回归测试见 [inline.rs](../crates/zeta-syntax/tests/inline.rs)。
