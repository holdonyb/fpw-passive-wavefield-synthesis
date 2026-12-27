# 外域唯一性、净空与孔洞

设 $n\ge 2$，$k>0$。障碍是一组有限个两两不交的声软闭球，允许空组，$\Omega$ 为其开外域。距离及径向导数使用欧氏长度。以下结论沿用 [Passive.lean](../Passive.lean) 的定义。

| 结论 | Lean 入口 |
|---|---|
| 出射齐次解为零，同一球阵、波数和入射波的任意两解在外域上一致，迭代导数表达式也相等 | [exterior_vanish、exterior_unique、exterior_jets](../Passive/Rellich.lean) |
| [局部合成](synthesis.zh.md)所选球阵有解，并且该问题的每一个解都满足同样的逼近要求 | [synthesis_every_solution](../Passive/Rellich.lean) |
| 任意紧集在足够大净空下的可达闭包等于自由波包闭包 | [threshold、all_clearances_iff](../Passive/Closure.lean) |
| 任意厚球壳上都有一个光滑局部目标，与所有允许声软场的函数值隔着统一正误差，即使可在孔中放球 | [shell_value_gap、shell_obstruction_all_clearances](../Passive/FluxGap.lean) |

零核证明只要求外域 $C^2$、Helmholtz 方程、边界上的外侧连续零迹和方向一致的 Sommerfeld 条件。它不假设梯度在边界存在极限，也不要求事先知道远场展开。在这一结论的基础上，[另一个证明](dirichlet.zh.md)给出了任意预先指定有限不交球阵的存在性和外域光滑性。

## 1　从连续零迹得到守恒律

记 $s=|u|^2$、$Q_j=\Re(\bar u\,\partial_j u)$、$J_j=\Im(\bar u\,\partial_j u)$。将 $Q_j,J_j$ 以及 $u$ 在闭障碍中补零。补零后的 $u$连续，非零处为 $C^2$ 解。设 $p$ 是紧支撑实 $C^2$ 函数，在 $\Omega$ 外每一点的某邻域常值。记

$$
I=\nabla(p^2)\cdot J,\qquad
W=(2|\nabla p|^2+k^2p^2)s .
$$

$I$ 在障碍附近恒为零，其余处连续，故可积。$W$ 连续且紧支撑。我们要证 $\int I=0$。直接把含有 $\nabla u$ 的向量场延拓过边界会遇到正则性问题。

取光滑非降函数 $\chi$，在 $(-\infty,0]$ 上为零，在 $[1,\infty)$ 上为一，$0\le\chi'\le C$，$C>0$。固定 $t>0$，令

$$
g(s)=
\begin{cases}
\chi(1+t\log s),&s>0,\\
0,&s\le0,
\end{cases}
\qquad A=4Ct.
$$

它在零附近恒为零，且 $0\le s g'(s)\le Ct$。对 $\sigma=\pm1$ 定义

$$
V_j=p^2g(s)[AQ_j+\sigma g(s) J_j].
$$

在 $u=0$ 的每一点，整个向量场在该点的某个邻域为零，故 $V$ 全局 $C^1$ 且紧支撑。在非零处逐项求导，使用 $\sum_j\partial_j J_j=0$ 与 $\sum_j\partial_j Q_j=|\nabla u|^2-k^2s$，得到

$$
\operatorname{div}V\ \ge\ \sigma g^2 I-A g W .
$$

具体地，$Q_j^2+J_j^2=s|\partial_j u|^2$ 及 $2|Q_jJ_j|\le s|\partial_j u|^2$ 使 $4\sigma gg'Q_jJ_j$ 至少为 $-Ag|\partial_j u|^2/2$。剩余的一半梯度平方吸收 $2p(\partial_jp)AgQ_j$，损失至多 $2Ag(\partial_jp)^2s$。还有 $2Ag'Q_j^2\ge0$。零点处两侧同为零。

散度积分为零，故 $\sigma\int g^2 I\le A\int W$。当 $t\downarrow0$，$g\to1$ 于 $s>0$，而 $s=0$ 处 $I=0$。用 $|I|$ 控制并分别取两个符号，即得

$$
\int_{\mathbb R^n}\nabla(p^2)\cdot J\,dx=0 .
\tag{1}
$$

对应 [Shield](../Passive/Shield.lean)、[Energy](../Passive/Energy.lean)、[Current](../Passive/Current.lean)、[Conservation](../Passive/Conservation.lean) 和 [ExteriorCurrent](../Passive/ExteriorCurrent.lean)。这里无需辐射条件。

## 2　任何净空均不能消除的球壳误差

给定 $0<a<b$，记 $K=\{a\le |x|\le b\}$。取 $a<\alpha<\beta<b$，令

$$
p_{\alpha,\beta}(x)=\chi\left(\frac{\beta^2-|x|^2}{\beta^2-\alpha^2}\right),
\qquad \nabla(p_{\alpha,\beta}^2)=S_{\alpha,\beta}(x)x .
$$

$S_{\alpha,\beta}\le0$，台阶变化保证某处严格为负，支撑包含在较小的闭壳内。只要 $K\subset\Omega$，这个截断在每个障碍点附近常值。由 (1)，无论孔中有多少个球，$x\cdot J$ 都不能在小闭壳上处处严格同号。

取 [径向出射解](../Passive/Radial.lean) $F$，令 $f(x)=F(|x|)$。由径向常微分方程，

$$
r^{n-1}\left(F'(r)\overline{F(r)}-F(r)\overline{F'(r)}\right)
$$

在 $r>0$ 为常数。出射渐近给出非零常数 $2ik|c|^2$，其中 $r^{(n-1)/2}e^{-ikr}F(r)\to c\ne0$，$r^{(n-1)/2}e^{-ikr}F'(r)\to ikc$，见 [outgoing_farD](../Passive/Radial.lean)。故 $f$ 的径向流严格同号。由于小闭壳紧，该符号在一阶导数及值的充分小扰动下保持。[内部估计](../Passive/LocalControl.lean)将整个 $K$ 上同波数解的函数值逼近提升为小闭壳的一阶逼近。结合 (1) 得某个只依赖目标和球壳的 $\varepsilon>0$，使任意这种外域零迹解都在 $K$ 上某点满足 $|u-f|\ge\varepsilon$。这给出 [FluxGap](../Passive/FluxGap.lean) 的两个结论。排除的范围包括任意入射和任意有限阶。这里使用了壳厚，单个球面上的值误差不控制法导数。

还有一条独立的自由波包检验。[球面平均](../Passive/SphericalMeans.lean)把任意有限同频平面波和在半径 $r$ 的平均写成一个复常数乘以公共实函数。若能一致逼近径向 $f$，任意两个壳内半径的值须满足 $F(t)\overline{F(r)}-F(r)\overline{F(t)}=0$。在 $t=r$ 求导与上述非零常数矛盾。这证明 [shell_not_packet](../Passive/Shell.lean)，并经第 6 节推出大净空下的误差下界。

## 3　外层配对趋零

以下 $u$ 为出射齐次解。在某个固定的闭球以外，所有点均属 $\Omega$，选固定球壳 $a\le |x|\le b$ 在该球以外。写 $D_x u=x\cdot\nabla u$，定义复双线性配对

$$
L_{a,b}(v)=\int S_{a,b}(x)\left(v D_x u-u D_x v\right)dx .
$$

对需要使用的核 $v$，在所有足够大的 $r=|x|$ 处有 $A|v|,A|\partial_r v|\le C$，其中 $A=r^{(n-1)/2}$。由 Sommerfeld 条件，任取 $t>0$，充分远处有 $A|\partial_r u-iku|\le kt$。令 $w=A|u|$，$J_r=\Im(\bar u\,\partial_r u)$。则

$$
A^2J_r\ge k w^2-ktw=kt(w-t)+k(w-t)^2,\qquad
w\le t+\frac{A^2J_r}{kt}.
$$

取 $\lambda=C(k+1)/(kt)$，代入三角不等式得到

$$
A^2\left(|v\partial_r u-u\partial_r v|-\lambda J_r\right)\le C(2k+1)t .
$$

在 $R\le r\le2R$ 上有 $0\le -S_{R,2R}r^2\le16\sup|\chi'|$。将最后一个不等式乘以 $-S_{R,2R}r/A^2$ 再积分。$S_{R,2R}rJ_r$ 的积分因 (1) 为零，右侧被常数倍的 $tR^{-n}$ 乘以壳体积控制。因此

$$
L_{R,2R}(v)\longrightarrow0 .
\tag{2}
$$

见 [FarSlope](../Passive/FarSlope.lean) 和 [FarPair](../Passive/FarPair.lean)。证明只用测试函数的远处界。实际使用的两个测试函数均在充分远处光滑，拆分各积分时分别验证可积性。

## 4　点源、共轭点源与两个相位

对任意 $|y|>b$，取 $F_y(x)=F(|x-y|)$，$v=F_y$ 或 $v=\overline{F_y}$。两者都满足上节的远处界并在 $x\ne y$ 处解同一方程。记 $p=p_{a,b}$。取 $\rho>0$ 充分小，$R$ 充分大，使 $b+2\rho<|y|$、$|y|+2\rho<R$。以

$$
p_{R,2R}^2-p^2-p_{\rho,2\rho}(\cdot-y)^2
$$

为紧支撑测试函数。它在障碍及极点附近消失。对无散度向量场 $v\nabla u-u\nabla v$ 作分部积分，外层配对等于固定层配对加上以 $y$ 为中心的小层配对。见 [GreenTest](../Passive/GreenTest.lean) 与 [GreenAnnulus](../Passive/GreenAnnulus.lean)。

令 $z=x-y$，$r=|z|$，小层配对的被积函数为

$$
-w_\rho(z)\,r^{n-2}\left(v(x)D_z u(x)-u(x)D_zv(x)\right),\qquad
w_\rho(z)=-\frac{S_{\rho,2\rho}(z)}{|z|^{n-2}} .
$$

这里 $D_z$ 取向量 $z$ 的方向导数，权重在小壳外取零。$w_\rho$ 非负且 $w_\rho(\rho z)=\rho^{-n}w_1(z)$，故其总质量是与 $\rho$ 无关的 $M>0$。径向解的归一化为 $r^{n-1}F'(r)\to-1$、$r^{n-1}F(r)\to0$，共轭核也一样。由于 $D_z u(x)=O(r)$，乘在 $-w_\rho$ 上的因子趋于 $u(y)$。先用 (2)，再缩小内层，便有

$$
L_{a,b}(F_y)=L_{a,b}(\overline{F_y})=M u(y).
\tag{3}
$$

这个符号由小层前的负权重及外层配对的分解共同决定。[PinMass](../Passive/PinMass.lean) 和 [PoleValue](../Passive/PoleValue.lean) 在二维也适用。

固定单位向量 $d$，令 $y=sd$，$f_s=s^{(n-1)/2}e^{-iks}F_{sd}$。因为 $|x-sd|=s-d\cdot x+O(1/s)$ 在有界集上一致成立，

$$
f_s\longrightarrow g(x)=c e^{-ikd\cdot x}.
$$

先在稍大的球上得到一致值极限，再由内部估计在固定球壳上得到一阶收敛。对共轭函数也成立。$L=L_{a,b}$ 关于测试函数的值和一阶导数连续。由 (3) 得 $e^{iks}L(f_s)=e^{-iks}L(\overline{f_s})$。分别沿 $e^{iks}=1$ 及 $e^{iks}=i$ 的序列取极限，得到 $L(g)=L(\bar g)$ 和 $L(g)=-L(\bar g)$。所以 $L$ 消去所有方向的平面波，也消去一切有限波包。

欧氏闭球 $|x|\le b$ 的补集连通，$F_y$ 在该球的开邻域为光滑解。由[离散 Runge 逼近](runge.zh.md)可在球上作一阶逼近，故 $L(F_y)=0$。再由 (3) 得所有 $|y|>b$ 上 $u(y)=0$。对应 [FarTests](../Passive/FarTests.lean)、[FarPlane](../Passive/FarPlane.lean)、[OuterFunctional](../Passive/OuterFunctional.lean)、[OuterLimits](../Passive/OuterLimits.lean)、[OuterRunge](../Passive/OuterRunge.lean) 与 [OuterConclusion](../Passive/OuterConclusion.lean)。

## 5　传播零值与外域唯一性

在任意开连通区域，若 Helmholtz 解在非空开片为零，它在全域为零。形式化证明采用径向平均。固定局部连续延拓 $w$，使其在所用中心附近的闭球上等于解。取连续函数 $g$，在 $[r^2,\infty)$ 上为零，记

$$
T_gw(x)=\int g(|y|^2) w(x-y)\,dy .
$$

由反射换元，所有同频单位方向平面波对这个算子有相同的特征值。局部闭球上使用波包一致逼近，可得在解为零的中心 $x$ 有 $T_gw(x)=0$。不必除以特征值。

若所有这样的平均在一个开片上均为零，取 $h(t)=\int_{r^2}^{t}g(s)\,ds$，沿 $v$ 对 $T_hw$ 的核求导。令 $\ell_v(y)=v\cdot y$，得到

$$
0=2\big(\ell_v(x)T_gw(x)-T_g(\ell_v w)(x)\big).
$$

所以乘以任何线性函数仍有平均消失性质。迭代并用 Stone–Weierstrass 定理，结论适用于卷积支撑上的任意连续实乘子。对实部和虚部分别使用后可取乘子 $\bar w$。以 $g(t)=\max(r^2-t,0)$ 测试 $|w|^2$，得到实际的零球。若某点在零集内部的相对闭包中，在该点附近先固定一个更大的闭球，再取足够近的零片中心，其零球即包含该点。故零集内部在区域内既开又闭。见 [RadialMoments](../Passive/RadialMoments.lean)、[WeightedDensity](../Passive/WeightedDensity.lean)、[ExteriorPropagation](../Passive/ExteriorPropagation.lean)。

[外域几何](../Passive/ExteriorGeometry.lean)从全空间逐个删除闭球。紧性及不交性允许每个待删闭球在原开域内稍作扩张。$n\ge2$ 时环带连通，若删球后有开分离，则环带落在一侧，把稍大的开球放回该侧便分离了原域，矛盾。因此第 4 节的远处零值能传到整个外域。

将这一结论应用于同一问题的两解之差，得到总场和散射场在外域上各自相等。外域是开集，逐次求导保留此等式。再用 [Passive.Synthesis](../Passive/Synthesis.lean) 的存在见证，就得到 [synthesis_every_solution](../Passive/Rellich.lean) 的非空性与全称结论。其中合成要求的 $C^m$ 正则性从存在见证沿开外域上的等式转移。单独的导数表达式等式不主张已证明任意阶正则性。各球内部的任意延拓不参与比较。

## 6　任意紧集的大净空闭包

取任意紧集 $K$。固定 $m$、$k$、单位入射方向 $d$ 和由实际函数产生的目标导数。下面两种逼近都要求每个正误差有一个共同见证，同时控制 $K$ 上从零阶到 $m$ 阶的全部有序坐标导数。

- $P$ 表示可用有限个同波数自由平面波的复线性组合逼近。
- $A(b)$ 表示可用固定入射的物理总场逼近，球阵与 $K$ 的净空严格大于 $b$。

若 $P$ 成立，用一个闭球罩住 $K$。把逼近波包本身作为该闭球上的目标，调用已证局部合成，再限制回 $K$，得到每个 $b>0$ 的 $A(b)$。

反之，先选定包含 $K$ 的闭球 $B$，再取 $b_*(K)>0$ 至少为 $B$ 的欧氏直径。若 $K$ 非空，固定 $x_0\in K$。净空严格大于 $b\ge b_*(K)$ 使每个球与 $B$ 分离，因为 $|y-x_0|\le b$ 对所有 $y\in B$ 成立。故任何见证总场在 $B$ 的开邻域解方程。对它使用离散 Runge 逼近，再与原目标误差相加，得到 $P$。$K$ 为空时用空波包即可。Lean 中罩住 $K$ 的闭球可取乘积范数闭球，净空始终按欧氏长度计算。

因此同一个只依赖 $K$ 的阈值适用于所有允许的波数、方向、阶数和目标。每个 $b\ge b_*(K)$ 都有 $A(b)\iff P$，也有 $(\forall b>0,\ A(b))\iff P$。若 $P$ 失败，[uniform_gap](../Passive/Closure.lean) 给出对所有足够大净空及所有入射方向都有效的正误差下界。对没有达到此阈值的指定净空，[完整闭包定理](cavity.zh.md)保留允许的内球，并用局部零迹解或波包加出射校正来刻画可达类。[锐阈值定理](sharp.zh.md)进一步给出了对所有频率均可省掉内球的充要条件。
