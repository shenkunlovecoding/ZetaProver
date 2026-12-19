# 数学标准库 M2–M4

基线 4144330（上轮 Python 重写已独立提交）。目标：M2 set 集合代数/构造与生成式化简；M3 function 关系/函数/像/函数空间；M4 order 等价类/商结构/序与格。每阶段以独立 ZF 闭导出、同名客户端单模式重放、可检索 catalog、文档、测试和单独提交验收。

M2：256 个不同闭导出、29 对模块/客户端及跨模块分配律通过。M3：283 个闭导出（280 个不同 RPN；恒等图有三个跨组别名），47 对模块和客户端通过，原像并集客户端通过。下一步发布 M4。

# 数学标准库 M0 / M1

目标为 M0 跨模块定义、批量实例化、局部见证与结构检索，以及 M1 的 ZF 命题逻辑、量词、有界量词和唯一存在。保留旧 PA 与集合 catalog 的作用域。每阶段验证独立客户端、测试、索引和重放后单独提交。

基线为 experiment/zp-gpu-local 的 31a327a。M0 提交 bbc8d1d，示例位于 examples/m0。M1 完成 37 个模块、127 个闭导出，见 docs/foundation-library.md。420 项 Rust 测试和 10 项 Python 测试通过，四个 catalog 验证通过，全库 466 脚本重放成功，四模式零差异。M0/M1 无待办。

# PA-NumberTheory 状态

## 目标与验收

完成 PA-NumberTheory 1.0：在 PA-Core 1.0 之上提供整除、奇偶、同余、带余除法、gcd/lcm、素数与有限编码的可重放定理库。

每个里程碑需要可执行且闭合的 `.zp` 导出、独立客户端、相关测试、与实现一致的文档和 catalog；按 `AGENTS.md` 同步版本并自动提交。最终按仓库入口重放所有受影响脚本并运行项目要求的验证。

## 当前状态

- 基线：`main`，项目版本 v0.17.0；PA-Core 1.0 已完成，GVN 与 batch session 复用已落地。
- PA-Core catalog 已刷新并验证 145 exports / 123 sources；PA-Core statements 未变。
- B1 已完成：整除自反/传递/加法/乘法/零单位边界/反对称/有条件减法；奇偶分类/互斥/后继切换/加法四格/乘法四格；同余反身/对称/传递/模零/加法与乘法相容。新增 modules 和 compound clients 均在最终文件上通过真实 CLI replay；没有新 kernel 规则、公理或 `ax_lem`。
- 关键步数：整除反对称/减法（16134/10850；clients 16322/13725）；同余模零/加法/乘法（286/3803/9925；clients 360/4192/10319）；奇偶 successor/disjoint/addition/multiplication 组件（105/222/709/1061；1138/1505/1956/1930；3544/5721/8259）；奇偶乘法四格 compound client 17763。直接同余传递 compound client 为 5838 步。
- B2 核心也已落地：`divrem_exists` / client 1587/1736 步；`divrem_unique` / client 6765/9513 步。B2 余数界、`a<b`、`b=1`、递推和整除 iff 余数为零仍待完成。
- Source API 改善：`exists_intro`、`assume_exists`、`unfold_exists`、`deduct_hyp`、`ex_elim_infer` 和 `generalize_as` 展开为 primitive；B1 首批九个 modules 的 primitive step counts 保持原值。`check` 要求自由参数 identity 集相同，再递归比较嵌套量词和局部 combinator normal forms；alias capture 负例与 nested-check 正反回归通过。
- 验收：NumberTheory catalog 31 entries / 27 sources；其 catalog verifier 通过。`cargo test`、`cargo clippy --all-targets` 通过；`tools/replay_all.py` 重放 340 scripts、0 失败；`tools/verify_session.py` 的 340×4 模式结论/步数无 mismatch。
- `thinking-effort-loaded.json` 是既有未跟踪文件，保留。

## 下一续接点

B1 的 proofs、compound clients、双 catalog 与全库验证已经齐备。当前自然暂停点：检查并提交 B1 milestone，然后暂停。恢复后继续 B2 remainder properties/recurrence，再进入 B3 gcd/lcm/Euclid、B4 素数和 B5 有限编码；PA-NumberTheory catalog header 保持 `in-progress`，不得宣称 1.0 已发布。

## 主要决定

- 保持小型可信内核与显式 primitive proof trace；优先用现有 Nat/逻辑库构造数论结论，不为方便扩展公理。
- 构造性优先；需要经典逻辑的结果必须明确标注并沿用现有 classical gate。
- 以 `.zp` 闭合证明和独立 client 为实际交付，不把计划文档或包装现有公理误报成新推导。
