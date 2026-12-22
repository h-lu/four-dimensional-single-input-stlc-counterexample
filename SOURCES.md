# 来源与复用边界

## 本次证明的目标

唯一的论文基准是提交 `4c2fc97c7c8c6881f2bc12d52cad9699eaf4e2ac` 的 [§§1–3](../sections/core.tex)。[对应表](CORRESPONDENCE.md) 标明了各段落和替代证明。项目没有把其他控制系统的结论作为假设或导入项。

## 公开 Lean 和 Palomar 核查

先在本项目锁定的 Mathlib 源码中检索 `small-time local controllability`、`control-affine system` 和 `bang-bang` 等表达，再对公开 Lean 项目检索 `"small-time local controllability" language:Lean`、`"finite-jet" language:Lean` 与 `STLC "control" language:Lean`，并查阅 [Palomar Registry](https://palomar-registry.org/) 的相关公开索引。这一范围内未定位到已经证明本稿标量输入主定理的条目。检索受公开索引覆盖限制，不构成数学优先权或注册状态声明。

| 实际核对的公开版本 | 与本题的关系 |
| --- | --- |
| Haibo Lu 的[双输入项目](https://github.com/h-lu/four-dimensional-stlc-counterexample/tree/b1953aa04a6d408d08aa2c2c7b3a15ccf04a44b5/formalization)，Lean 4.34.0-rc2 | [原始命题](https://github.com/h-lu/four-dimensional-stlc-counterexample/blob/b1953aa04a6d408d08aa2c2c7b3a15ccf04a44b5/formalization/Paper.lean) 用三个向量场，两个控制独立驱动 $\dot x=u,\ \dot h=v$，另有 $\dot y=h$。状态、输入数和高度方程都与本稿有别。核对了 [Theorem11](https://github.com/h-lu/four-dimensional-stlc-counterexample/blob/b1953aa04a6d408d08aa2c2c7b3a15ccf04a44b5/formalization/STLC/Theorem11.lean)、[Jet](https://github.com/h-lu/four-dimensional-stlc-counterexample/blob/b1953aa04a6d408d08aa2c2c7b3a15ccf04a44b5/formalization/STLC/Jet.lean) 和 [Peak](https://github.com/h-lu/four-dimensional-stlc-counterexample/blob/b1953aa04a6d408d08aa2c2c7b3a15ccf04a44b5/formalization/STLC/Peak.lean) 的量词和峰值比较办法。 |
| 同一作者的 [Palomar 分发版](https://github.com/h-lu/four-dimensional-stlc-palomar/tree/694312c2aa9bd99a387e7d20326bd5344886e262)，Lean 4.36.0 | [Defs](https://github.com/h-lu/four-dimensional-stlc-palomar/blob/694312c2aa9bd99a387e7d20326bd5344886e262/FourDimensionalSTLC/Defs.lean) 和 [Statement](https://github.com/h-lu/four-dimensional-stlc-palomar/blob/694312c2aa9bd99a387e7d20326bd5344886e262/FourDimensionalSTLC/Statement.lean) 仍指向双输入问题。借鉴其投影到一维后计算单项式迭代导数的证明，并补入任意 $\varepsilon$、两场全部混合偏导和精确的首次差异阶。 |

## 改编说明和许可

上述两份公开 Lean 代码均适用 Apache License 2.0。[原项目许可](https://github.com/h-lu/four-dimensional-stlc-counterexample/blob/b1953aa04a6d408d08aa2c2c7b3a15ccf04a44b5/formalization/LICENSE) 和 [Palomar 分发版许可](https://github.com/h-lu/four-dimensional-stlc-palomar/blob/694312c2aa9bd99a387e7d20326bd5344886e262/LICENSE) 与本地 [许可副本](THIRD-PARTY-APACHE-2.0.txt) 的 Git blob 均为 `d645695673349e3947e8e5ae42332d0ac3164cd7`。各改编文件开头已注明来源。许可说明仅对应复用部分，不替稿件或新增成果另行授予许可。

- [Model](ScalarSTLC/Model.lean)、[Basic](ScalarSTLC/Basic.lean) 和 [Wellposed](ScalarSTLC/Wellposed.lean) 沿用欧氏坐标、可测控制、绝对连续解和逐坐标微分的写法，改为两个向量场、一个实控制和本稿的三角积分顺序。
- [Jet](ScalarSTLC/Jet.lean) 改编上述 `Statement.lean` 的单项式证明和[公开 Audit](https://github.com/h-lu/four-dimensional-stlc-counterexample/blob/b1953aa04a6d408d08aa2c2c7b3a15ccf04a44b5/formalization/Audit.lean) 的坐标偏导识别。[Audit](ScalarSTLC/Audit.lean) 复用了四维欧氏球的平方和换算。两份本地规格均直接从 Mathlib 定义出发。
- [Inspect](verification/Inspect.lean) 参考[原核验脚本](https://github.com/h-lu/four-dimensional-stlc-counterexample/blob/b1953aa04a6d408d08aa2c2c7b3a15ccf04a44b5/formalization/verification/Inspect.lean) 检查内核环境，修改了命名空间、目标、模块清单和规格文件导入检查。核验代码在库外运行。
- 原系统的有限段精确运动、参考弧的切向逼近、负回路选择、转向与填球，以及标量输入下的光滑障碍、峰值原函数比较和时间阈值，在本项目内逐项证明。库的直接外部依赖只有 Mathlib。

## 基础库和工具

- [Mathlib 固定版本](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) 采用 [Apache 2.0](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/LICENSE)。主要调用[绝对连续微积分基本定理](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean)、[区间积分的几乎处处微分](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/LebesgueDifferentiationThm.lean)、[Grönwall 比较](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/Gronwall.lean)、多元多项式和迭代导数库。其余依赖版本列于 [Lake 清单](lake-manifest.json)。
- [Lean 4.36.0 内核回放工具](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/LeanChecker.lean) 用同一 Lean 内核重放已有声明。导出检查的两个程序均打印 `Lean default kernel accepts the solution`，不据此宣称两个独立内核通过。
- 额外复核使用 [Lean4Lean 固定提交](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436)，其[工具链](https://github.com/digama0/lean4lean/blob/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436/lean-toolchain) 对应 Lean 4.36.0，适用 [Apache 2.0](https://github.com/digama0/lean4lean/blob/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436/LICENSE)。检查器只在本地缓存中构建，未加入本项目依赖或改动已安装的工具链。
