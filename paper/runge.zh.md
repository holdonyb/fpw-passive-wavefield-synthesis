# 紧集上的离散 Runge 逼近

这份说明对应 [Passive.Runge](../Passive/Runge.lean) 及其依赖，证明原接口 [HerglotzApproximation](../Passive.lean)。它不调用散射解的存在性、唯一性或可达性。

## 结论

设 $n\ge 2$，$k>0$，$|d|=1$，$m\in\mathbb N$，非空紧集 $K\subset\mathbb R^n$ 的补集连通。若 $u$ 在 $K$ 的某个开邻域属于 $C^2\cap C^m$ 并满足 $(\Delta+k^2)u=0$，那么对每个 $\varepsilon>0$ 存在有限个实单位向量 $a_j$ 和复数 $b_j$，使

$$
\left|D_\ell\left(e^{ikd\cdot x}+\sum_j b_j e^{ika_j\cdot x}-u(x)\right)\right|<\varepsilon
\qquad (x\in K,\ |\ell|\le m).
$$

这里 $\ell$ 为任意有序坐标列表，空列表给出函数值。每个点、每个列表都使用同一个有限和。以下先讨论函数值，最后处理全部导数。点积在复化后采用双线性延拓。

## 一、沿一条复直线除去特征多项式

暂将观测紧集记作 $E$。取 $C(E,\mathbb C)$ 上连续复线性泛函 $L$，假设它消去所有实单位方向的平面波。令

$$
F(\zeta)=L(e^{i\zeta\cdot x}),\qquad P(\zeta)=k^2-\zeta\cdot\zeta.
$$

固定坐标 $j$ 和实向量 $\xi$，考虑 $\zeta=\xi+ze_j$。记 $\xi_\perp=\xi-\xi_j e_j$。当 $P=0$ 时，若 $\xi_\perp\ne 0$，取 $v=\xi_\perp/|\xi_\perp|$。此时 $\zeta=k(v\cos w+e_j\sin w)$，其中 $w$ 可以取复数。事实上，对 $a^2+b^2=1$，$a+ib$ 非零，取复对数即可同时实现余弦 $a$ 和正弦 $b$。由实圆上的消去性和一元恒等定理，$F(\zeta)=0$。若 $\xi_\perp=0$，两根本身就在实球面上。重根出现于 $|\xi_\perp|=k$。此时再对圆参数在 $w=0$ 求导，得到 $e_j$ 方向导数为零，因而二重零点也能消去。

故沿此线 $F/P$ 延拓为整函数 $Q_\xi(z)$。按 $\xi_\perp$ 选定商后有 $Q_\xi(s)=Q_{\xi+s e_j}(0)$，$s\in\mathbb R$。设 $|x_j|\le R$ 于 $E$。以任意 $z$ 为中心，半径 $1,3,5$ 中至少有一个使圆周到两个根的距离均不小于 $1$。每个根至多排除一个半径。由最大模原理，

$$
|Q_\xi(z)|\le\|L\|\exp(R(|\operatorname{Im}z|+5)).
$$

可测性可从无奇点处的商沿趋于该点的移位取极限得到。每条线只有两个可能的例外点。参见 [Division](../Passive/Division.lean)。

## 二、用热核把消去性传到观测集之外

对 $t>0$ 令

$$
W_t(y)=\int_{\mathbb R^n} Q_\xi(0)\exp\big(tP(\xi)-i\xi\cdot y\big)\,d\xi .
$$

将被积式换成 $Q_\xi(z)\exp(tP(\xi+ze_j)-i(\xi+ze_j)\cdot y)$。当 $y$ 为实向量，所得积分对 $z$ 为整函数，实 $z$ 时由平移不变性等于原积分，故处处相等。取 $z=-i/t$，若 $y_j>R+1$，有

$$
|W_t(y)|\le\|L\|e^{5R+tk^2}(\pi/t)^{n/2}\exp(-(y_j-R-1)/t)\longrightarrow 0.
$$

对 $0<a<b$，先在固定频率处对时间积分。由 $PQ=F$、Fubini 定理和高斯积分，

$$
W_b(y)-W_a(y)=\int_a^b L(G_t(x-y))\,dt,\qquad
G_t(w)=(\pi/t)^{n/2}\exp(tk^2-w\cdot w/(4t)).
$$

因此在 $E$ 外令 $W_0=W_1-\int_0^1 L(G_t(x-y))\,dt$。对每个与 $E$ 不交的紧集，在其足够小的复邻域上，$\operatorname{Re}((x-y)\cdot(x-y))$ 对 $x\in E$ 有严格正下界。由此既得 $W_t\to W_0$ 的局部一致收敛，也得到 $W_0$ 沿实方向复化后的局部解析性。$W_0$ 已经在一个远端开半空间为零。沿小球内各条直线应用一元恒等定理，可把零值传播到 $E^c$ 中与该半空间连通的部分。参见 [Heat](../Passive/Heat.lean)、[Kernel](../Passive/Kernel.lean)、[Support](../Passive/Support.lean)。

## 三、把算子移到紧支撑函数上

令 $f\in C_c^2(\mathbb R^n)$，并假设 $(\Delta+k^2)f$ 的闭支撑在上一步能传播到的部分内。对每个 $t>0$，两次分部积分及高斯变换给出

$$
\int W_t(y)(\Delta+k^2)f(y)\,dy
=L\left(\int G_t(x-y)f(y)\,dy\right).
$$

左边由支撑上的一致收敛趋于零。右边作 $t=s^2$ 和 $y=x-sv$ 的代换，在 $E$ 上一致趋于 $(2\pi)^nL(f|_E)$。这个系数严格为正，故 $L(f|_E)=0$。由复 Hahn–Banach 定理，$f|_E$ 在有限平面波和的一致闭包内。参见 [Transfer](../Passive/Transfer.lean)、[Annihilator](../Passive/Annihilator.lean)、[Packets](../Passive/Packets.lean)。

## 四、加厚紧集和同时控制导数

用光滑截断把 $u$ 延伸成 $f\in C_c^2\cap C_c^m$，在 $K$ 的一个邻域上保持原值。此时 $S=\operatorname{supp}((\Delta+k^2)f)$ 紧且与 $K$ 不交。上一步需要在 $K$ 的小闭邻域 $E$ 上逼近。直接假定加厚后的补集仍连通可能出错。

为此只要求 $S$ 的每个点能在 $E^c$ 内连到远端。$K^c$ 连通且开，每个这样的点可沿有限条线段到达远半空间。路径的紧性给出与 $K$ 的正距离，起点附近的小球也可使用同一条路径。有限覆盖 $S$ 后即可统一选定足够小的加厚量。Lean 直接用连通集的粘合和紧性证明这一步。参见 [Cutoff](../Passive/Cutoff.lean)、[Collar](../Passive/Collar.lean)。

取非负光滑核 $b$，积分为 $1$，支撑足够小。由各 $D_\ell f$ 的一致连续性，$b*f$ 在 $K$ 上对全部列表的误差小于 $\varepsilon/2$。再选有限波和 $g$，使 $\|g-f\|_{C(E)}<\eta$，其中 $\eta$ 选到使每个列表都满足 $\eta\|D_\ell b\|_{L^1}<\varepsilon/2$。通过分部积分把导数移到核上，得到

$$
\sup_{x\in K}|D_\ell(b*g-b*f)(x)|\le\eta\|D_\ell b\|_{L^1}.
$$

卷积只将每个方向的系数乘上一个复数。最后在中间波包里加入一个方向 $d$、系数 $-1$ 的项，再加上规定的入射波，有限和保持原值。这一代数操作只发生在逼近步骤。参见 [JetIntegral](../Passive/JetIntegral.lean)、[PacketCalculus](../Passive/PacketCalculus.lean)、[Density](../Passive/Density.lean)。

## 五、与物理问题的关系

[Runge](../Passive/Runge.lean) 说明任意有限波包连同入射波本身也是光滑的 Helmholtz 目标。因此，若局部合成已知，对这种目标应用一次便给出被动实现。反过来，由上面的逼近定理和被动实现各用一次半误差即可得到局部合成。两者在 $n\ge 2$ 时等价。单独的离散逼近不会产生声软边界，也不会检验出射条件。
