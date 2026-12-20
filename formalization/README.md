# 四维单输入 STLC 有限射流反例的 Lean 证明

本目录对应冻结稿 `4c2fc97c7c8c6881f2bc12d52cad9699eaf4e2ac` 的定理 1.1 及其有限射流推论。证明入口是 [ScalarSTLC.lean](ScalarSTLC.lean) 中的 `ScalarSTLC.theorem_1_1`。从 [Model.lean](ScalarSTLC/Model.lean) 末尾的 `Statement` 可直接读出全部量词。上级目录保留冻结时的稿件、说明和校验清单。

## 结论

固定 $p=(x,c,y,z)\in\mathbb R^4$ 和一个标量控制 $u$。令 $\theta=(1+u)/2$，原系统为
$$
\dot x=u,\qquad \dot c=(1-u)x,\qquad \dot y=\theta xc,\qquad
\dot z=\theta(2x^2c+y)^2-x^2y^2 .
$$

- 对任意 $T>0$，存在原点的一个四维开球，其中每一点都由有限段 $\pm1$ 控制在恰好 $T$ 时刻到达。可达性定义要求存在真实的绝对连续轨迹。球半径与所需段数可以依赖于时间。
- 只在漂移场的第四坐标加 $\varepsilon x^{2k}$。对所有 $k\ge1,\ \varepsilon>0$ 和所有 Lebesgue 可测、几乎处处 $|u|\le1$ 的控制，若
  $$
    0\le\tau\le T\le\min\left\{\frac18,
    \left(\frac{6\varepsilon}{(2k+1)2^k k!}\right)^{1/8}\right\},
  $$
  则 $x(\tau)=0$ 蕴含 $z(\tau)\ge0$。因此整条负 $z$ 半轴缺失，扰动系统不满足 STLC。
- 在上述同一原系统上，给定任意 $N$，取 $k=\lfloor N/2\rfloor+1$、$\varepsilon=1$。两个向量场在零点的所有总阶 $\le N$ 的状态导数均保持，输入场保持不变。两套系统均为多项式、处处解析，漂移在原点为零。首次导数差异恰在 $2k$ 阶。

## 阅读入口

| 要核查的内容 | 位置 |
| --- | --- |
| 一个固定系统先于所有阶数的存在量词 | [`finite_jet_counterexample` 和 `no_analytic_order`](ScalarSTLC.lean) |
| 直接按方程、平方和开球、有限切换点和任意可测控制书写的命题 | [`Paper.cover` 和 `Paper.exclude`](ScalarSTLC/Paper.lean) 及其[桥接证明 `Paper.check`](ScalarSTLC/Audit.lean) |
| 完整证明路线、符号和与正文的差别 | [论文与 Lean 对照](CORRESPONDENCE.md) |
| 在 Lean 编辑器中按段落跳到定义或证明 | [可编译的声明索引](verification/Index.lean) |
| 公开项目、Palomar、Mathlib 和许可 | [来源与复用边界](SOURCES.md) |
| 编译、定理类型、公理清单、内核依赖遍历与回放 | [验收日志](verification/acceptance.log) |

证明还包括任意允许控制下的有限时间存在唯一性、可达集的精确时刻等价式、同一小球内任意两点的连接，以及 §3 光滑障碍的完整正积分估计。正面部分用距离比较证明有限控制的逼近，并在严格不等式构成的开集里选定有限轨迹后精确闭合。负面部分直接对任一允许解做峰值估计。正文的定量附录、最优切换次数与两条补充评注未列入此次验收。

## 复核

使用 `lean-toolchain` 指定的 Lean 4.36.0、Git、Bash 和 Python 3 标准库。Mathlib 锁定在 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在新副本中先取得清单所列依赖并准备相应缓存。已有完整缓存时可跳过第一条命令。在本目录运行

```bash
lake exe cache get
./check.sh
```

[check.sh](check.sh) 检查九个依赖的 Git 版本，执行 `lake clean ScalarSTLC`，确认没有旧项目产物后执行 `lake build`。清理仅作用于本项目，Mathlib 及其依赖可沿用锁定版本的编译缓存。警告按错误处理。之后依次检查

1. [Check.lean](verification/Check.lean) 作为库外使用者重新匹配命题、打印定义并执行 37 条 `#print axioms`。脚本逐条比对名称与公理白名单。
2. [Inspect.lean](verification/Inspect.lean) 核对全部 25 个模块和导入边界，遍历本项目全部声明的类型及证明依赖，拒绝本地公理、非安全或部分定义以及非白名单公理。此次遍历从 487 个不同的本地声明出发，访问 47,828 个内核声明。351 个定理条目含编译器生成的等式等辅助声明。
3. 每个子模块单独运行 `leanchecker`，最后执行 `leanchecker --fresh -v ScalarSTLC`，把根模块及传递导入在空环境中重新交给 Lean 内核。逐模块使用独立进程是因为本机同一进程批量读取多个 `.olean` 时曾以 139 退出。

最终公理并集为 `propext`、`Classical.choice`、`Quot.sound`。证明中没有 `sorry`、`admit` 或自加公理。只想检查主定理类型和公理时，可在已有构建上单独运行

```bash
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true verification/Check.lean
```

[Index.lean](verification/Index.lean) 按正文顺序列出 130 个可跳转的名称，含上面的 37 个公理检查目标。可另用 `lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true verification/Index.lean` 核对这些名称和类型。

## 附加回放

- [export.sh](verification/export.sh) 将上述 37 个声明及其依赖以 `leanexport` 导出，再分别运行 `leanchecker --from-export` 和 `leanchecker-paranoid --from-export`。[两次输出](verification/export.log) 都标为 Lean 默认内核。中间文件留在 `.lake/verification/`，无需提交。使用此项需安装这两个核验程序和导出程序。
- [independent.sh](verification/independent.sh) 使用 [Lean4Lean](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436) 的另一套类型检查实现，目标是导入整个项目的独立使用者 `verification.Check`。本机预装版读取 `.olean` 时报告版本头不兼容，故改用上面固定提交、相同 Lean 4.36.0 和相同 Batteries 版本重新构建。该版本的多模块批处理也曾以 139 退出，遂选用单一使用者的 `--fresh` 模式回放全部导入。[运行记录](verification/independent.log) 显示共检查 414,035 个声明。这个计数包括使用者模块导入的库，前述 47,828 则只统计从项目声明实际引用到的内核依赖。此工具未进入证明依赖。

如需复跑附加检查，在上述 Lean4Lean 固定提交的独立源码目录执行 `lake build lean4lean`，再回到本目录运行

```bash
./verification/export.sh
./verification/independent.sh /path/to/lean4lean/.lake/build/bin/lean4lean
```

[verification/SHA256SUMS](verification/SHA256SUMS) 固定此次本地交付的源码、配置、说明及核验记录。从本目录执行 `sha256sum -c verification/SHA256SUMS` 可检查这一快照。若要继续扩写证明，新增模块时同步更新 `verification/Inspect.lean` 的模块清单。
