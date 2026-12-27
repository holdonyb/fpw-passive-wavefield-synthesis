# 孔内放球何时改变可逼近的场

设 $n\ge 2$，$K\subset\mathbb R^n$ 为任意紧集，净空 $b>0$。把所有有界补分支并入 $K$，记所得紧集为 $\widehat K$。以 $A_{k,d,b}^m(K)$ 表示给定波数、单位入射方向和净空时，物理总场在 $K$ 上的 $m$ 阶可达闭包，以 $P_k^m(K)$ 表示同阶有限自由平面波和的闭包。两者都要求同一个函数的所有指定导数同时逼近，见 [AtClearance 和 ByPackets](../Passive/Closure.lean)。

## 一　几何判据及量词

[sharp_threshold](../Passive/SharpThreshold.lean) 证明

$$
\begin{aligned}
&\bigl(\forall k>0,\ \forall |d|=1,\ \forall m\ge0,\quad A_{k,d,b}^m(K)=P_k^m(K)\bigr)\\
&\hspace{2em}\Longleftrightarrow\quad
\forall x\in\widehat K,\ \exists y\in K,\quad |x-y|\le b .
\end{aligned}
$$

阶数均为整数。右侧即 [Blocked](../Passive/HoleRadius.lean)，也适用于空集。由于物理净空是严格不等式，等号在排除内球的一侧。满足该判据时，[固定净空定理](cavity.zh.md)排除所有非空内球组，任意波数和阶数均可化为自由波包问题。

反过来，只需固定任一单位方向和任一正阶数，对所有正波数要求等式，就已推出几何判据。更精确地，判据失败时有 $k_0>0$，对所有 $0<k<k_0$、所有单位方向和所有 $m\ge1$，物理闭包严格较大。见同文件的 `universal_iff` 和 `low_frequency_iff`。这个逆向论证没有对任一指定的大波数或任意紧集上的零阶比较下结论。

## 二　可放入的任一内球都给出低频见证

固定一个合规内球，记球心为 $y$、半径为 $a$。设 $f$ 为已经构造的径向出射基本解的径向函数。用

$$
[z,w]=z\overline w-w\overline z,\qquad
g(r)=\frac{[f(r),f(a)]}{[f'(a),f(a)]}
$$

得到实值驻波。分母非零来自径向通量，两项满足同一实系数方程，故 $g(a)=0$，$g'(a)=1$ 且

$$
(r^{n-1}g')'=-k^2r^{n-1}g .
$$

取 $L$ 使 $K$ 中每点到 $y$ 的距离不超过 $L$。若 $k^2L^{n+1}<a^{n-1}$，则 $a<r\le L$ 上 $g,g'$ 都为正。否则考察导数第一次变为零之前的区间。此时 $g$ 递增，加权导数不增，因而 $0<g'\le1$ 且 $g(r)\le r-a$。加权导数在第一次归零前下降的总量由中值定理至多为 $k^2L^{n+1}$，小于其初值。证明见 [TurningPoint](../Passive/TurningPoint.lean)、[Standing](../Passive/Standing.lean) 和 [standing_real](../Passive/SharpThreshold.lean)。

令 $v(x)=g(|x-y|)$。这是球外局部解，球面上的连续迹为零。因此对任意入射方向和精度，可保留该内球并把所有新增球放到任意远处，使总场逼近 $v$。这里的实值目标可以随 $k$ 改变，同一个 $k$ 下各方向及各阶数共用它。

## 三　用有限伸缩检验一阶误差

取 $B>0$ 使 $\widehat K$ 在原点半径 $B$ 的闭球中，进一步要求 $kB<\pi/2$。对任意 $0<sB<\pi/2$，函数 $q(x)=\cos(s x_1)$ 在填孔集上为正，且 $(\Delta+s^2)q=0$。

设实值 $C^2$ 函数 $w$ 在 $K$ 上为正，在填孔集上满足 $(\Delta+s^2)w\le0$。选 $c>0$ 使 $w\ge c$ 于 $K$。如果填孔集中有 $w\le0$ 的点，则 $(w-c)/q$ 的最小值 $\lambda$ 为负，且在 $\widehat K\setminus K$ 中取得。该点有一个开邻域包含在填孔集中，故 $w-\lambda q$ 在这里取得局部最小值 $c$。其拉普拉斯非负，与 $\Delta(w-\lambda q)\le-s^2c<0$ 矛盾。这一步只用紧性和开集内部的二阶检验，不要求孔壁光滑。见 [Minimum](../Passive/Minimum.lean) 和 [PositiveFill](../Passive/PositiveFill.lean)。

如果整空间解 $u$ 的一阶误差足够小，令 $w=\operatorname{Re}u$，则在整个 $K$ 上

$$
w(x)>0,\qquad (x-y)\cdot\nabla w(x)>0 .
$$

这两个严格裕量来自 $v$ 的正值、正径向导数和紧性。用坐标导数控制第二式的误差时，上界为 $nL$ 乘最大一阶误差。见 [growth_gap](../Passive/FirstJetGap.lean)。

先用 $s=k$ 得 $w>0$ 于 $\widehat K$。取充分小的 $t>0$，设 $s=(1+t)k$ 使 $sB<\pi/2$。由导数的连续性与紧性，可统一取 $t$ 使

$$
z(x)=w(y+(1+t)(x-y))-w(x)>0,\qquad x\in K .
$$

直接计算 $(\Delta+s^2)z=(k^2-s^2)w\le0$ 于 $\widehat K$。再用一次前述检验，必有 $z(y)>0$，而定义给出 $z(y)=0$。见 [no_growth](../Passive/Dilation.lean)。有限伸缩只用到 $u$ 的二阶导数。

于是每个这样的 $k$ 都有一个正的一阶分离量，排除所有整空间解，且自动排除更高阶逼近。见 [any_room_real](../Passive/SharpThreshold.lean)。还可先用物理总场逼近 $v$ 到该分离量的一半。若任一自由波包闭包中的场能以小于四分之一分离量的误差逼近这个总场，再取同样精度的自由波包便得矛盾。这样选出的**一次实际实验**同时对所有 $m\ge1$ 有效，阵列可以依赖入射方向。填孔集邻域上的经典解经过 Runge 逼近也在所排除的范围内。见 [physical_gap 和 through_fill](../Passive/PhysicalGap.lean)。

## 四　在厚球壳上只比较函数值

这里允许任意正波数。设球阵非空，全部闭球包含在 $|x|\le t$ 内，$0<t<r$。取原点为中心的闭球壳 $t\le |x|\le r$。若实际总场在该球壳上能被自由波包依函数值一致逼近，则它在 $|x|>t$ 上必与某个整空间解相同。

证明在 $t<\alpha<\beta<r$ 之间取二阶连续可微的截断函数的平方。整空间波包满足带截断的 Green 公式。过渡带严格位于开球壳内，内部导数估计把球壳上的函数值收敛升级为过渡带上的一阶收敛，故可将公式传给总场。公式给出的势在 $|x|<\alpha$ 内解齐次方程，在 $t<|x|<\alpha$ 与总场相同，两部分拼成整空间解。见 [through_shell](../Passive/ShellTest.lean)。

然而，[no_entire](../Passive/ExactShell.lean) 排除了任何非空外域开集上的这类相等。唯一延拓先把相等推到整个连通外域。整空间解减去入射平面波后仍满足无穷远辐射条件，空阵的外域唯一性使差恒为零。于是入射波自身必须有零迹，与其模长恒为一矛盾。由此 `strict_value_gap` 给出严格正的函数值误差下界。若内边界接触障碍，延拓论证只用开球壳，仍然有效。将其解释成有正净空的物理实验时，另需核对净空。

具体地，任给 $b>0$，取原点单位闭球和 $b+2\le |x|\le b+3$。该阵列满足严格净空，任意正波数和单位入射方向下，它自己的总场在所有阶数上当然都物理可达，但连函数值也不能用自由波包任意逼近。见 [one_ball_shell](../Passive/ExactShell.lean)。这与[出射极点的通量障碍](exterior.zh.md)考察的对象不同。后者给出连物理场也无法逼近的目标。
