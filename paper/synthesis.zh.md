# 固定入射下的被动实现

本文给出 [Passive.Synthesis](../Passive/Synthesis.lean) 的证明路线。它与[离散 Runge 定理](runge.zh.md)合起来，在 [Passive.lean](../Passive.lean) 的原定义下给出全维、任意有限导数阶数的局部合成。这里用多层有限球阵。层内各球等半径，不同层可用不同半径，球心无须共球面。

## A　精确结论

给定 $n\ge2$，$k>0$，实单位向量 $d$，入射 $p(x)=\exp(ikd\cdot x)$。令 $K\subset\mathbb R^n$ 为补集连通的非空紧集，$v$ 是其开邻域上的复值 $C^2\cap C^m$ Helmholtz 解。给定任意 $m\in\mathbb N$、$\varepsilon>0$、$b_0>0$，存在有限个两两不交的正半径闭球，各自到 $K$ 的距离严格大于 $b_0$。在其并集的开外域上存在总场 $U=p+s$。$U,s$ 满足 Helmholtz 方程，$U$ 在每个球面连续取零迹，$s$ 满足方向一致的 Sommerfeld 条件。对所有长度不超过 $m$ 的有序坐标列表 $\ell$ 和所有 $x\in K$，

$$
|D_\ell U(x)-D_\ell v(x)|<\varepsilon .
$$

同一个配置和同一个总场同时满足所有误差。可先用 $\varepsilon/2$ 调用结论，从而给出严格的统一误差裕量。两个输入均单独成立，其中被动实现适用于每个指定的有限波包，包括其附加波完全抵消入射的情形。

## B　物理约定

全篇以 $|\cdot|$ 记欧氏长度或复数模。用 $q=(n-1)/2$、$l=n-2$ 和 $\widehat x=x/|x|$。辐射条件是 $|x|^q(\partial_r-ik)s(x)\to0$。入射振幅为一，方向和相位不事后调整。散射解的物理条件仅涉及外域和球面。代码在球内安排值以保持逐点分解，既不要求球内满足方程，也不从中推出唯一性。

## C　依赖顺序

| 步骤 | 主要 Lean 入口 | 产物 |
|---|---|---|
| 局部解到波包 | [Density](../Passive/Density.lean) | 任意阶的同一有限波包 |
| 径向解与球面测度 | [Radial](../Passive/Radial.lean)、[Sphere](../Passive/Sphere.lean) | 出射核与外侧迹公式 |
| 单球层势 | [PhysPole](../Passive/PhysPole.lean)、[PhysAverage](../Passive/PhysAverage.lean)、[PhysRadiation](../Passive/PhysRadiation.lean)、[Trace](../Passive/Trace.lean) | 外域方程、辐射条件、边界误差 |
| 波形及采样 | [Profile](../Passive/Profile.lean) | 任意相位、任意净空的稀疏点群 |
| 单层球阵 | [Optics](../Passive/Optics.lean)、[WeakRaw](../Passive/WeakRaw.lean) | 小范数响应与小迹误差 |
| 精确修正与层间组合 | [PhysRepair](../Passive/PhysRepair.lean)、[PhysJoin](../Passive/PhysJoin.lean)、[PhysAttain](../Passive/PhysAttain.lean) | 精确解边界方程，并控制任意有限层的代价 |
| 有限波包到真解 | [PhysAssemble](../Passive/PhysAssemble.lean)、[Interior](../Passive/Interior.lean)、[Finish](../Passive/Finish.lean) | 实际配置、外域解与全部导数 |
| 合成 | [Synthesis](../Passive/Synthesis.lean) | 两个输入及局部合成 |

## D　构造次序

先选一个包含 $K$ 的大观测球，留出导数估计所需的内外余量。将目标逼近为 $p+\sum_j\beta_j\exp(ik a_j\cdot x)$。对每项在大球上另选一个近似它、且在远处趋零的波形。每个波形的指定系数均分到许多弱层，每一新层放在已有层的远外侧。先精确解单层内的边界方程，再用旧层的完整响应抵消新层在旧壁上的迹。旧层在新壁上产生的反馈可任意减小，因此能再次精确求逆。每一步使用有限个球。最后用内估计提升导数。

## E　关键引理与证明

### 1　各维共用的径向出射解

置 $\alpha=(n-3)/2$，取

$$
F(r)=\frac1{\Gamma(n-1)}\int_0^\infty
 e^{(ik-t)r}t^\alpha(t-2ik)^\alpha\,dt,\qquad r>0 .
$$

复幂取主支。对 $r$ 属于任一正紧区间，任意固定阶导数只在积分核上增加 $(ik-t)^m$，在零端有 $t^\alpha$ 可积，在无穷端有指数衰减。将 $-e^{(ik-t)r}t^{\alpha+1}(t-2ik)^{\alpha+1}$ 对 $t$ 求导积分，两端为零，得到

$$
 F''+\frac{n-1}{r}F'+k^2F=0.
$$

令 $s=rt$。在远处对 $F$ 和 $F'$ 取支配极限，有

$$
 r^q e^{-ikr}(F,F')\longrightarrow (c,ikc),\qquad
 c=\frac{\Gamma(\alpha+1)(-2ik)^\alpha}{\Gamma(n-1)}\ne0 .
$$

在零端对导数总有 $r^{n-1}F'\to-1$，对 $n>2$ 有 $l r^l F\to1$。例如换元后近端第 $m$ 阶导数的主要因子是 $s^\alpha(ikr-s)^m(s-2ikr)^\alpha$。对 $\alpha\ge0$ 用固定多项式增长上界，对 $\alpha=-1/2,m=1$ 用 $|ikr-s|\le |s-2ikr|$，余下 $s^{-1/2}$ 可积。二维令 $g(x)=F(e^{-x})-x$。导数极限给出 $g'(x)\to0$，由积分估计 $g(x)/x\to0$，所以 $F(r)/(-\log r)\to1$。参见 [RadialScale](../Passive/RadialScale.lean) 与 [RadialLog](../Passive/RadialLog.lean)。

### 2　球面核的质量与边界极限

令 $\mu$ 为以单位球内体积按方向推前所得的球面概率测度。正交反射保体积。对单位 $v$、$z=v\cdot u$、$0<t<1$，写 $Q=1-2tz+t^2$，$D=Q^{-n/2}$。对反射不变性取一阶变化并对坐标求和，得

$$
\int ((n-1)zD-nt(1-z^2)D/Q)\,d\mu=0 .
$$

具体取关于直线 $v+h e_i$ 的反射 $R_i(h)$，对 $u_iD(v\cdot u)$ 的变换积分求导。$h=0$ 时，反射为 $2vv^\top-I$，变化为 $2[(e_i-v_i v)v^\top+v(e_i-v_i v)^\top]$。坐标求和后得到上式的两倍。求导可在 $t<1$ 的紧子区间上进行，分母一致远离零。

直接求导得 $\int(1-tz)D\,d\mu$ 与 $t^{n-1}\int(t-z)D\,d\mu$ 为常数，分别是 $1,0$。取 $x=v/t$ 后有

$$
P(x,u)=\frac{|x|^2-1}{|x-u|^n},\qquad
\int P(x,u)\,d\mu=\int |x-u|^{-l}\,d\mu=|x|^{-l}.
$$

在 $|x|=1$ 上，后一积分由 Fatou 引理至多为 $1$。对角点的弱核与零振幅相乘时定义为零。因 $P$ 非负，质量趋一，离开 $v$ 的固定邻域后一致趋零，故对连续 $\phi,A,B$ 且 $B(0)=0$，从任意外侧路径 $x\to v$，

$$
\int\left(P(x,u)A(|x-u|)+\frac{B(|x-u|)}{|x-u|^l}\right)\phi(u)\,d\mu
\longrightarrow A(0)\phi(v)+\int\frac{B(|v-u|)}{|v-u|^l}\phi(u)\,d\mu.
$$

弱项在近对角处由小振幅乘质量上界控制，远处为连续核。相同估计保证右边关于 $v$ 连续。详见 [SphereAngular](../Passive/SphereAngular.lean)、[SphereFlux](../Passive/SphereFlux.lean)、[SphereBoundary](../Passive/SphereBoundary.lean) 和 [SphereLayer](../Passive/SphereLayer.lean)。

### 3　把单球边界误差化为小算子

球心 $y$，半径 $a$，球面点 $y+au$，观测点 $X$。写 $r=|X-y-au|$，$r_0=|X-y|$。使用核

$$
L(X,u)=-2a^{n-1}\frac{(X-y-au)\cdot u}{r}F'(r)
       +l a^lF(r)+\mathbf1_{n=2}\frac{F(r_0)}{F(a)}.
$$

二维只取足够小的半径，第一节保证 $F(a)\ne0$。令 $S\phi(X)=\int L(X,u)\phi(u)\,d\mu$。这是外域的出射 Helmholtz 解。径向方程给出单极子方程。常向量方向导数与拉普拉斯交换，给出双极子方程。对每个外域点，邻域闭包与球面有正距离，故任意阶空间导数可在紧参数积分下计算。

以下核对辐射条件。设 $z$ 在有界集内，$r=|X-z|$，则 $|X|/r\to1$ 且 $\widehat{X-z}\cdot\widehat X\to1$ 一致成立。由方程和远处极限，

$$
r^qe^{-ikr} F'(r)/r\to0,\qquad
r^qe^{-ikr} (F''(r)-F'(r)/r)\to (ik)^2 c.
$$

径向函数的二阶导数在方向 $w,u$ 上等于
$(\widehat{X-z}\cdot w)(\widehat{X-z}\cdot u)(F''-F'/r)+(w\cdot u)F'/r$。取 $w=\widehat X$，第一项的主部与 $ik$ 倍一阶导数抵消，余项对单位 $u$ 一致趋零。乘回模为一的相位不影响估计。对连续密度积分后仍成立。

令 $x=(X-y)/a,\ \rho=|x-u|$，定义

$$
 A(\rho)=-(a\rho)^{n-1}F'(a\rho),\qquad
 J(\rho)=
 \begin{cases}
 l(a\rho)^l F(a\rho)& n>2,\\
 1& n=2,
 \end{cases}
 \qquad B=J-A.
$$

令 $A(0)=J(0)=1$。利用 $2(x-u)\cdot u=|x|^2-1-\rho^2$，核精确等于
$P(x,u)A(\rho)+B(\rho)/\rho^l+\mathbf1_{n=2}(F(r_0)/F(a)-1)$。
于是外侧迹为 $\phi+E_a\phi$，其中
$\|E_a\|\le \sup_{0\le\rho\le2}|B(\rho)|\to0$。二维中央单极子恰好恢复常数模。外部任意路径的极限都被保留，不能靠给球面单独赋零值满足它。

### 4　小球在远处的场

记
$$
 \kappa(a)=\begin{cases}l a^l&n>2,\\(-\log a)^{-1}&n=2.\end{cases}
$$
它从零右侧连续趋零且在小正半径为正。任给上限 $a_0>0$，所有充分小的正 $\kappa$ 都可在 $(0,a_0)$ 取到。参见 [PhysDrive](../Passive/PhysDrive.lean)。

当 $a\downarrow0$ 且 $r_0\to\infty$ 时，$r_0^q e^{-ikr_0} L(X,u)/\kappa(a)\to c$，对球面参数一致。事实上 $|r-r_0|\le a$，双极子权重除以 $\kappa$ 趋零，单极子在高维恰好有权重 $\kappa$，二维的 $1/(F(a)\kappa)$ 则趋一。特别地，对所有充分小的 $a$ 和足够大的 $r_0$，

$$
|S\phi(X)-S\psi(X)|\le(\lvert c\rvert+1)\frac{\kappa(a)}{r_0^q}\|\phi-\psi\|_\infty .
$$

取驱动 $\phi(u)=-p(y+au)$。对任一固定观测球 $|X|\le B$，
$|X-y|-|y|+\widehat y\cdot X\to0$ 一致成立，由平方差公式直接可得。定义

$$
Z_W(y,X)=(W/|y|)^q e^{ik|y|}p(y)e^{-ik\widehat y\cdot X}.
$$

对每个 $\eta>0$，$a$ 足够小、$|y|$ 足够大时，对所有 $0<W\le2|y|$ 有
$$
|W^q S\phi(X)+\kappa(a)c\, Z_W(y,X)|\le\eta\,\kappa(a).
$$
这里先给定 $B,\eta$，再选半径和距离阈值。参见 [OpticsKernel](../Passive/OpticsKernel.lean) 和 [Optics](../Passive/Optics.lean)。

### 5　能衰减的波形与任意相位的点群

要逼近单位方向 $a_*$ 的平面波，取一个靠近 $-a_*$ 的小闭立方体 $Q_*$。可使 $1/2<|y|<2$ 且 $|y|+d\cdot y$ 在其上有正下界。当 $a_*=d$ 时，先把中心沿横向略微挪开再缩小立方体。这里使用 $n\ge2$。选定

$$
 H(X)=\frac1{|Q_*|}\int_{Q_*}|y|^{-q}e^{-ik\widehat y\cdot X}\,dy .
$$

对给定紧集，核的一致连续性保证 $H$ 与所需波任意接近。还需 $H(X)\to0$。若 $|X_j|\to\infty$，先取 $\widehat X_j\to v$ 的子列。平移变量 $y\mapsto y-v/(k|X_j|)$，振荡因子之比趋于
$$
 G(y)=\exp\left(i\frac{1-(\widehat y\cdot v)^2}{|y|}\right).
$$
立方体边界为零测集，故对任一连续振幅，积分与其乘以 $G$ 后的积分之差趋零。固定整数 $m$，重复此操作可把振幅乘以 $((1+G)/2)^m$，仍只改变趋零量。除一条直线外，指数中的实角在 $(0,2]$，故因子的模严格小于一。先让 $j\to\infty$ 再让 $m\to\infty$，由支配收敛得所需衰减。每条逃向无穷的序列都有这样的子列。参见 [ProfilePhase](../Passive/ProfilePhase.lean)、[ProfileDecay](../Passive/ProfileDecay.lean)。

设 $Q_*$ 边长 $h_*$，每边等分成 $M$ 段，取 $N=M^n,\ W=M^2$。每个小格取左下角 $y_i$，把 $W y_i$ 替换为 $Y_i=(W+t_i)y_i$。给定任意单位复数 $z$，可使
$\exp(ik(|Y_i|+d\cdot Y_i))=z$，其中 $0\le t_i\le3\pi/(k\inf_{Q_*}(|y|+d\cdot y))$。因此任给 $B,\delta>0$，取 $M$ 足够大有

$$
W>B,\qquad W^q/N=1/M<\delta,\qquad W/2\le |Y_i|\le2W,\qquad
\inf_{i\ne j}|Y_i-Y_j|>B,
$$
$$
\left|\frac1N\sum_i Z_W(Y_i,X)-z H(X)\right|<\delta\quad (|X|\le B).
$$

最后一步是紧参数集上一致的黎曼求和。中心位移有界，故距离至少是原网格间距的一半。对不同格点，$(W/|Y_i-Y_j|)^q$ 可用下式控制，

$$
\prod_{\nu=1}^n
\sqrt{\frac{(1+4/h_*)M}{1+|i_\nu-j_\nu|}} .
$$

这由最大坐标差控制距离及 $q=(n-1)/2$ 得到。利用 $1/\sqrt{m+1}\le 2(\sqrt{m+1}-\sqrt m)$，各坐标求和后得到
$\sum_{j\ne i}(W/|Y_i-Y_j|)^q\le C N$。同一个 $H,C$ 对所有后来的 $z,B,\delta$ 都有效。参见 [ProfileGrid](../Passive/ProfileGrid.lean)、[ProfileRows](../Passive/ProfileRows.lean)、[Profile](../Passive/Profile.lean)。

### 6　从单波形到有小迹误差的球阵

对非零复振幅 $\beta$，固定 $z$ 使 $-cz/|c|=\beta/|\beta|$。取小强度 $h>0$，选点群后令层内每个球的半径满足
$$
\kappa(a)=\frac{h|\beta|W^q}{N|c|}.
$$
由于 $W^q/N$ 可以任意小，第 4 节允许选取这样的任意小半径。各球的驱动空间为连续复函数的有限直积，取最大范数。把单球出射解相加得原始响应 $L$，在第 $i$ 个球面，迹等于本球的 $\phi_i+E_a\phi_i$ 加上其余球的光滑场。

具体估计如下。给定 $\tau>0$，半径取到使自作用误差至多 $\tau/2$。在其余球面，距相应球心至少为中心间距的一半。由第 4 节的远处估计与第 5 节的行和界，全部异球作用至多 $C_1h$，故只须先取足够小的 $h$。在任给的内观测球 $|X|\le B$，各球距离至少为 $W/4$，所以响应之差的范数至多 $M_0h$ 乘驱动之差。$M_0$ 与 $\tau,B,h$ 无关。固定这组球后，同一估计还说明所有单位驱动的场在足够远处一致趋零。

在驱动等于 $-p$ 的限制时，第 4 节的各项误差求和后至多为 $\eta h|\beta|/|c|$。主项为
$-h|\beta|\,c\,N^{-1}\sum_i Z_W(Y_i,X)/|c|$，与 $h\beta H$ 的差至多 $h|\beta|\delta$。依次选 $\eta,\delta$，使总误差不超过 $h\tau$。量词的关键顺序为先固定 $M_0$，再任给 $\tau$，再取足够小的 $h$，最后任给 $B$ 后布阵。见 [WeakDriver](../Passive/WeakDriver.lean)、[WeakCloud](../Passive/WeakCloud.lean)、[WeakFocus](../Passive/WeakFocus.lean)、[WeakRaw](../Passive/WeakRaw.lean)。

### 7　把边界条件精确解出

对原始响应 $L$，写 $T$ 为其在全部球面上的迹映射。若残差 $I-T$ 的 Lipschitz 常数 $\delta\le 1/2$ 且 $T(0)=0$，对于每个边界数据 $v$，方程
$$
w=v+(I-T)w
$$
在上述完备空间有唯一不动点。于是 $L(w)$ 的迹严格等于 $v$。两组数据相减即可得到
$$
\|w(v)-w(v')\|\le(1+2\delta)\|v-v'\|,\qquad
\|w(v)-v\|\le2\delta\|v\|.
$$
因此若原始响应在观测球的 Lipschitz 界为 $M$，修正后至多 $M(1+2\delta)$，且对 $-p$ 增加的误差至多 $2M\delta$。每一步仍使用原来的出射层势，满足原方程。该求逆只针对实际构造的球阵。参见 [PhysRig](../Passive/PhysRig.lean) 和 [PhysRepair](../Passive/PhysRepair.lean)。

### 8　任意层数时的误差控制

称衰减目标 $H$ 具有预算 $(c_1,e_1)$，若对任意 $B,\eta>0$，能把阵列放在观测球外，构造对所有连续边界数据的精确出射响应，满足

* 在观测球上的 Lipschitz 界至多 $e^{c_1}-1+\eta$；
* 在数据 $-p$ 时，与 $H$ 的误差至多 $e_1e^{c_1}+\eta$；
* 零数据对应零场，单位驱动差的响应在远端一致趋零。

两个预算可以相加。先把第一层放到足够远，使第二目标在第一层的球面上模小于 $t$。再取大球包住第一层，且第一响应在此球外的 Lipschitz 界小于 $t$。第二层放到这个更大球外，在整个大球上达到其估计。记两层精确响应为 $P,Q$，内区代价为 $M,N$，目标误差为 $E,F$，$\gamma_j$ 表示取第 $j$ 层的迹。联合响应先取
$$
 P(v-\gamma_1Q(w))+Q(w).
$$

第一层迹已精确，第二层的实际迹为 $w+\gamma_2P(v-\gamma_1Q(w))$，故 $I-T$ 在该层的残差为 $-\gamma_2P(v-\gamma_1Q(w))$，其 Lipschitz 界至多 $t(1+N)$。联合内区代价至多 $M(1+N)+N$，目标误差至多 $M(F+t)+E+F$。再用第 7 节精确修正。给两层各留 $t$ 的松量，令 $t$ 足够小。极限代价为 $e^{c_1+c_2}-1$，极限误差至多
$e_1e^{c_1}+e_2e^{c_1+c_2}\le(e_1+e_2)e^{c_1+c_2}$。连续性使任意预先给定的松量都能在一次有限构造中达到。详见 [PhysJoin](../Passive/PhysJoin.lean) 和 [PhysAttain](../Passive/PhysAttain.lean)。

由第 6、7 节，每个弱目标 $h\beta H$ 可取预算 $(2M_0h,(1+2M_0)\tau h)$。令 $h=1/L$ 并用 $L$ 个弱层，总预算为 $(2M_0,(1+2M_0)\tau)$。先选 $\tau$ 控制最终误差，再选足够大的有限 $L$。因此完整 $\beta H$ 可取预算 $(2M_0,0)$。零振幅用空阵。任意有限和只须把预算逐项相加，最后一次选松量。尤其球层数增长时没有积累无控制的逐层常数。

### 9　由函数值提升到所有指定导数

在任意给定紧集稍外取较大闭球。小支撑的光滑径向非负核 $\chi$ 对每个单位平面波的卷积乘子是同一非零常数 $\lambda$。两单位方向可由一次保持体积的反射互换，故乘子不变。支撑足够小时相位的余弦为正，故乘子非零。对任意同波数波包 $g$ 有 $\chi*g=\lambda g$，于是

$$
 |D_\ell g(x)|\le |\lambda|^{-1}\|D_\ell\chi\|_1
       \sup_{y\in\operatorname{supp}\chi}|g(x-y)|.
$$

在大闭球上分别用[离散 Runge 定理](runge.zh.md)在全部指定导数上逼近两个局部解。对波包差套用上式再取逼近极限，就得到解之差的内估计。列表有限，故有共同的正函数值误差门槛。此步骤仅在内部光滑区域进行，与边界是否高阶光滑无关。代码见 [InteriorProbe](../Passive/InteriorProbe.lean) 和 [Interior](../Passive/Interior.lean)。

## F　边界情形

* 二维中央极点的权重、自作用的常数模和 $-\log a$ 渐近均单独处理。三维及以上用 $l a^l$。
* 重复方向、反向、指定入射方向本身及空波包均可。平移相位的分母在选定小立方体上有正下界。
* 薄集上的导数由邻域函数计算。补集连通用于一般局部场到波包这一步。有限波包本身是整个解。
* 每个球有正半径。外侧迹从联合开外域取得。阵列先满足严格净空，再在所要求的整块大球上控制误差。
* 任一有限步都可以有很大的球数和极远的球心。这里未给出球数、半径或总直径的统一资源上限。

## G　实际见证与证书

取边界数据 $-p$，把第 8 节解出的散射场与原入射相加。总场于外域外取零，散射场全空间按总场减去原入射定义。由已解出的外迹，边界连续性成立。外域开，远端包含足够大的所有点，所以改写球内值不改变外域导数及辐射条件。[Finish](../Passive/Finish.lean) 将这些字段打包为原见证。

[Audit.lean](../Audit.lean) 中的 **FullRegression.actual** 直接展开配置、方程、连续零迹、辐射和所有有序导数的共同误差裕量。**FullRegression.quiet** 对任一允许载体构造近似零场，并证明当误差不超过一时该见证的散射场不能在外域恒零。构造是存在性证明，不提供给定容差时的可执行球心求解器。

## H　依赖与适用条件

分析工具由 [锁定的 Mathlib](../lake-manifest.json) 提供。复分析中的去奇点和恒等定理用于一元整函数，Hahn–Banach 用于紧集上连续复函数的一致范数，支配收敛用于已给定可积上界的积分。反射变换以非零行列式和绝对值一使用换元公式。压缩映射只用于有限个紧球面连续函数空间的完备乘积。外域存在性、Rellich 唯一性和整个散射库都没有作为合成的前提。所有实际使用的定理连同类型参数都由 Lean 在各个应用点检查。

## I　容易失效的推理

早期模型允许单填导数表、在球面赋零而没有外侧连续迹，并误把球内延拓纳入唯一性。当前工作保持修正后的 41cf8ad 定义。离散逼近中扣除一个入射方向系数，不影响最终入射。对两项分析输入的反向等价只用于查找循环。这里物理见证来自层势和边界方程。每段的适用域与回放方法见[形式化状态](../FORMALIZATION_STATUS.md)和[验证日志](../VERIFICATION_LOG.md)。

## J　结论对应

| 要求 | 定理或范围 |
|---|---|
| 所有指定导数的离散逼近 | <code>Passive.Runge.herglotz</code> |
| 所有有限波包的真实被动实现 | <code>Passive.Physical.realization</code> |
| 两个输入及原局部合成同时成立 | <code>Passive.analytic_inputs_and_synthesis</code> |
| 仅取原局部合成 | <code>Passive.local_synthesis</code> |
| 任意预定半径、严格球间距与有限点精确插值 | 见[单独的固定半径推导](fixedradius.zh.md)和[核验范围](../review/README.md) |
| 共球面和总面积约束 | 另属原研究稿的几何加强 |
