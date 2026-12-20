# 冻结稿与 Lean 证明对照

本文档对应 Git 提交 `4c2fc97c7c8c6881f2bc12d52cad9699eaf4e2ac` 的 [正文 §§1–3](../sections/core.tex)、[中文证明 §§1–3](../PROOF.zh.md) 和 [编译稿](../output/pdf/scalar-stlc.pdf)。按原文标签定位，不依赖后续审稿分支的行号。下表中本项目的声明都在 `ScalarSTLC` 命名空间内。可在 [Lean 声明索引](verification/Index.lean) 中用编辑器的“转到定义”逐项查看证明。

## 1. 先读命题

[Model.lean](ScalarSTLC/Model.lean) 中的 `Statement` 是主验收命题。[ScalarSTLC.lean](ScalarSTLC.lean) 给出无前提证明 `theorem_1_1`，并将固定系统先于阶数的量词次序单列为 `finite_jet_counterexample`。若直接核对四条微分方程，另读 [Paper.lean](ScalarSTLC/Paper.lean) 的 `Paper.cover` 和 `Paper.exclude`。两份定义文件分别只导入 Mathlib。[Audit.lean](ScalarSTLC/Audit.lean) 的 `Paper.check` 证明第二份表述。两者共享底层数学证明。

| 冻结稿位置 | Lean 定义或结论 | 可直接核对的内容 |
| --- | --- | --- |
| §1 首段 | `E`、`Fields`、`rhs`、`Admissible`、`Solves` | 欧氏空间 `Fin 4`，坐标依次为 $x,c,y,z$。`Fin 2` 索引漂移场和输入场，共用一个实标量 $u$。时间限制测度是 `volume.restrict (Icc 0 τ)`，控制 Lebesgue 可测，几乎处处在 $[-1,1]$。向量轨迹绝对连续，向量导数几乎处处等于右端。 |
| §1 可达集与 STLC | `reachable`、`STLC` | 从原点出发，允许任意 $0\le\tau\le T$。存在 $T_0>0$，对每个 $0<T\le T_0$，原点属于可达集的拓扑内部。 |
| `eq:base` | [Basic](ScalarSTLC/Basic.lean) 的 `equations`、`perturbation`，`Paper.velocity_X`、`Paper.velocity_Y` | $\theta=(1+u)/2$，$q=2x^2c+y$，速度为 $(u,(1-u)x,\theta xc,\theta q^2-x^2y^2)$。`Y k ε` 只给漂移场的第四坐标加 $\varepsilon x^{2k}$，输入场定义相同。 |
| §1 多项式、解析性与平衡点 | [Jet](ScalarSTLC/Jet.lean) 的 `polynomial_X`、`polynomial_Y`、`PolynomialFields.analytic`、`regular_X`、`regular_Y` | 两个场的每个坐标均给出四元 `MvPolynomial` 求值证书，由多项式归纳证明处处实解析。$k\ge1$ 时扰动保持漂移平衡点。 |
| §1 等待与精确时刻 | [Wellposed](ScalarSTLC/Wellposed.lean) 的 `Solves.coord_lipschitz`、`reachable_exact`、`Regular.exact_time` | 任意连续漂移场及输入场、漂移在原点为零时，允许 $0\le\tau\le T$ 与恰好 $T$ 到达给出同一集合。先在原点用零输入等待，再平移原轨迹，用 Borel 代表元截断到 $[-1,1]$，得到处处有界的控制。 |
| §1 逐次积分 | [Wellposed](ScalarSTLC/Wellposed.lean) 的 `wellPosed_X`、`wellPosed_Y` | 任意有限非负时间、任意初态、任意允许控制下存在解，所有同初值解在该闭区间逐点相同。采用区间外任意延拓的函数表达。 |
| `th:main` 正面 | [Coverage](ScalarSTLC/Coverage.lean) 的 `bang_interior`、`reachable_interior`、`base_STLC`，`Paper.check_cover` | 对每个 $T>0$，先取一个正半径，再对球内每个目标选控制和真实轨迹。到达时刻恰好是 $T$。`Paper.ball_iff` 写成四个坐标的平方和，`Bang.finitelySwitched` 给出有限切换点集。 |
| `eq:obstruction` | [Exclusion](ScalarSTLC/Exclusion.lean) 的 `cutoff_pos`、`section_bound`、`negative_axis_missing`、`not_STLC_Y`，`Paper.check_exclude` | 对所有 $k\ge1,\ \varepsilon>0$ 使用原文时间阈值。只要求终点 $x=0$，推出 $z\ge0$，从而整条负 $z$ 半轴缺失。时间、控制及解均全称量化。 |
| `eq:jet` 与定理后推论 | `jet_Y`、`mixed_eq`、`mixed_Y`、`jet_iff`、`mixed_iff`、`first_discrepancy`、`no_order_suffices`、`no_analytic_order` | 每个 $N$ 可取 $k=\lfloor N/2\rfloor+1,\ \varepsilon=1$。同一固定 `X` 的两个场在零点直到总阶 $N$ 的 Fréchet 导数及任意有序坐标混合偏导都相同，包含零阶。对 $\varepsilon>0$ 两种匹配均等价于 $N<2k$，第 $2k$ 阶纯 $x$ 导数的第四分量之差等于 $\varepsilon(2k)!$。 |

`Admissible` 用 `NullMeasurable` 表达完备化意义的可测性。直接版 `Paper.exclude` 从 `AEMeasurable` 和 $|u|\le1$ 几乎处处出发，经 `hu.nullMeasurable` 与 `abs_le` 进入同一证明。正面构造实际给出 Borel 可测且处处取 $\pm1$ 的函数。没有对负面结论中的切换次数、振荡、分段正则性增添条件。

## 2. 固定系统怎样覆盖整邻域

| 正文 §2 | 文件和关键证明 |
| --- | --- |
| 常值段与拼接 | [Bang](ScalarSTLC/Bang.lean) 的 `Bang.measurable`、`Bang.admissible`、`Realizes.trans` 与 [Legs](ScalarSTLC/Legs.lean) 的 `Run.realizes` 给出分段轨迹、绝对连续性和时间平移后的几乎处处方程。拼接点的零测性也在证明内。 |
| 反射、平移和补时 | [Operations](ScalarSTLC/Operations.lean) 的 `Run.reverse`、`translate`、`double`、`pad`、`fill`。补时段依次用 $+1,-1,+1$，时长分别为 $\ell,2\ell,\ell$，所有坐标回到零。 |
| `eq:dilation` 和起步 | [Scaled](ScalarSTLC/Scaled.lean) 的 `Scaled.Witness`、`start`、`Witness.close`。同一组数据在每个 $b\ge0$ 下产生时长 $bt$、高度 $b^9P-b^{11}J$ 的有限轨迹。起步时长 $9$，末态前三坐标 $(1,-16,120)$，$P_0=564160/3$。 |
| `eq:profile` 和 `eq:fg` | [Profile](ScalarSTLC/Profile.lean) 的 `curve_deriv`、`curve_start`、`cancel`，以及 [ProfileBounds](ScalarSTLC/ProfileBounds.lean) 的 `cost_bound`、`total_bound`、`time_bound`、`return_bound` 与 `curve_good`。下文列出换元和参数的差别。 |
| 从参考弧得到有限控制 | [Tangency](ScalarSTLC/Tangency.lean) 的 `follows_closure`、[Approximation](ScalarSTLC/Approximation.lean) 的 `Scaled.step_closed`、`step_deriv`、`approximate`，再由 `Profile.curve_closure`、`good_open`、`finite_good` 取出一个真实的有限拼接。 |
| 正负回路与中间值 | [Loops](ScalarSTLC/Loops.lean) 的 `Loops.negative`、`positive_word`、`positive`、`interval`。正回路时长 $4h$、高度 $4h^9/3-4h^{11}/105$。把正负回路分别缩到零得到可达的开区间 $(-\rho,\rho)$。 |
| `eq:moments` 与 `eq:steer` | [Steering](ScalarSTLC/Steering.lean) 的 `Steering.up`、`down`、`Plan` 和 [Targets](ScalarSTLC/Targets.lean) 的 `Plan.triangle`、`adjust`、`ramp`、`steer`、`Steering.targets`。逐段精确计算 $R=c+x^2/2,\ S=R^2-c^2/2-2y$。用 $r,w,w,-2w$ 及末段斜坡实现任意前三坐标。时长 $d$ 和高度 $H$ 连续且在原点取零。 |
| 端点和精确时间 | `run_near` 先实现 $z_*-H$ 的回路，再转向，最后用零位移词补齐时间。`two_points` 另证 §2 末段的加强结论，利用反射和各 $T/2$ 时间，在同一小球内连接任意两点。 |

### 与正文证明的差别

1. 比较弧的参数取 $s=\tfrac12\log X$，故 `Xs s` 等于 $e^{2s}$。`Profile.B` 是单位参数中分配给 $-1$ 的时长率 $(34+30s)e^{-7s}$，`Profile.A` 是分配给 $+1$ 的时长率 $2X+B$。正文 `eq:fg` 的余项 $B$ 在这里直接写成 $e^s C^2/4$。两处字母用途不同。
2. 只需严格负高度和严格时间裕量。对 $L\ge1$ 用 $P\le500000 L$、$t\le35X$ 和 $J_{\mathrm{return}}\ge192 X^2L^2$，取 $a=T/200,\ L=1+10000/a^2,\ b=a/e^{2L}$。所选回路用时小于 $T/2$，另留 $T/2$ 给转向。主定理只需 $d,H$ 在原点连续，不依赖 `eq:steer` 的幂次估计。
3. 以距可行记录集的距离和 Grönwall 不等式证明逼近。记录为 $(x,c,y,P,t)$，末两项只记录代价与耗时。对每条记录追加一个正段和一个负段，计算其切向量并证明对闭包的保持性。由此验证 `follows_closure` 的全部假设。最后在开条件
   $$
   x>0,\qquad 2b(t+x)<T/2,\qquad P<b^2 y^2 x^3/3
   $$
   内选取 `words` 中的点。对选中的有限轨迹按其实际末端 $x$ 精确返回到 $0$ 并反射闭合。闭包只出现在选取轨迹以前，`reachable` 和 `bangEndpoints` 都要求真实解及端点等式。这个步骤不需要正文的网格误差速率。

## 3. 为什么排除适用于所有可测输入

| 正文 §3 | Lean 证明与使用的事实 |
| --- | --- |
| 实际峰值 | [AC](ScalarSTLC/AC.lean) 的 `Motion.ofSolves` 把任一满足 `Solves` 的解投影到坐标。`dx`、`c_bound`、`peak` 用绝对连续微积分基本定理得到 $a=\max \lvert x\rvert\le\tau/2$ 和 $\lvert c(t)\rvert\le2at$。 |
| `eq:smoothweight` | [Weight](ScalarSTLC/Weight.lean) 定义 $\delta=a/\exp(1/(8a^2))$ 及 $U,D,W,F$，并证明 `U_bounds`、`F_deriv` 等。 |
| `eq:two` | [Density](ScalarSTLC/Density.lean) 的 `Weight.density` 分别估计 $u=\pm1$，再用关于 $u$ 的仿射性覆盖整个区间。逐点下界为 $Q/8+a^4y^2-2\delta^4c^2$。 |
| `lem:smooth`、`eq:smooth` | [Lift](ScalarSTLC/Lift.lean) 的 `lift_ac`、`lift_rate` 处理 $z+F+\tfrac83\delta^4a^2t^3$。[Energy](ScalarSTLC/Energy.lean) 的 `Motion.integrated` 和 `smooth_barrier` 给出原文带完整正积分项的估计，损失恰为 $\tfrac83\tau^3a^6e^{-1/(2a^2)}$。 |
| 扰动的正贡献 | `Motion.lift_compare`、`peak_inequality` 直接比较带符号的原函数。在峰值时刻之前取 $\sigma=\operatorname{sgn}x(t_*)$，之后取 $\sigma=0$。由 $\sigma u\le1$ 得到贡献下界 $\varepsilon a^{2k+1}/(2k+1)$。`flat` 处理零峰值，也含零时长。 |
| 原文阈值与矛盾 | `Weight.exp_bound`、`loss`、`Motion.quantitative`、`cutoff_bound`、`Motion.nonnegative` 给出下式。`Motion.strict_if_moved` 还证明了只要 $x$ 曾离开零，返回截面时 $z$ 严格为正。 |

在 $0\le\tau\le1/8$ 时得到
$$
z(\tau)\ \ge\ a^{2k+1}
\left(\frac{\varepsilon}{2k+1}-\frac{2^k k!}{12}\tau^8\right).
$$
定义
$$
T_0(k,\varepsilon)=\min\!\left\{\frac18,
\left(\frac{6\varepsilon}{(2k+1)2^k k!}\right)^{1/8}\right\}.
$$
若 $\tau\le T\le T_0$，则括号至少为 $\varepsilon/(2(2k+1))$。`section_bound` 在全部允许的 $\tau,u,p$ 上应用此估计，`not_STLC_Y` 用任意原点球内的负轴点导出矛盾。

## 4. 范围

这里核验了冻结稿的主定理、有限射流推论、有限时间适定性、等待后的精确可达集等式、§2 末的两点加强结论和 §3 的光滑障碍估计。§3 后两条评注、定量附录的半径与切换次数、其余延伸问题以及文献上的优先权均不在此次形式化结论之内。
