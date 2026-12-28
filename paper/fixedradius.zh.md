# 任意指定球半径下的局部合成与有限点精确插值

可以在给出精度之前固定每个声软球的半径。例如，在三维中预先规定一米半径、十个波长的球间净距、至少一百个球，仍能用同一束给定的单位平面波，在闭球形观测区内逼近任一局部 Helmholtz 解，并在选定的有限点把所有一阶导数和函数值做成完全相等。球心、球数和布阵范围可以随目标及精度调整。

## 1　同时满足哪些条件

令 $n\ge2$、$k>0$、$|d|=1$。入射为 $p(x)=e^{ikd\cdot x}$。设 $K$ 是非空紧集，补集连通，$u$ 在包含 $K$ 的开集上是复值经典 $C^2$ 解，满足 $\Delta u+k^2u=0$。令 $S\subseteq K$ 为有限集。任取

- 观测误差 $\varepsilon>0$、逼近阶数 $m\ge0$、插值阶数 $j\ge0$
- 公共半径 $a>0$、观测净空 $b>0$、球间净距要求 $R\in\mathbb R$
- 非负整数 $q$，指定球数下限

则存在一个由两两不交的声软闭球组成的有限球阵。每球半径恰为 $a$，球数至少 $q$。每个闭球到 $K$ 的距离严格大于 $b$，每对不同闭球的距离严格大于 $R$。若 $R<0$，两两不交仍由球阵定义保证。外部散射问题有解，解在开外域唯一。**每个解**的总场 $U$ 均在开外域光滑，并满足

$$
\begin{aligned}
|D_\alpha U(x)-D_\alpha u(x)|&<\varepsilon
&& (x\in K,\ |\alpha|\le m),\\
D_\alpha U(x)&=D_\alpha u(x)
&& (x\in S,\ |\alpha|\le j).
\end{aligned}
$$

这里 $\alpha$ 是有序坐标列表，空列表取函数值。不同点可以任意接近。允许 $S$ 为空，$m$ 与 $j$ 可独立选取。局部正则性提升给出高阶导数。总场的球面外侧连续零迹、散射场的辐射条件、固定入射和严格净空使用[原问题定义](../Passive.lean)。

本版本的证据范围见[复核记录](../review/README.md)。Lean 入口为 [Move.interpolate_classical、interpolate_target 和 Interpolation](../Passive/ExactSamples.lean)。证明没有关于 $ka$、内本征频率或某个指定方向上散射振幅的附加前提。至于中心能否共球面、总表面积或球数上界，本证明没有给出相应控制。[解析研究稿](proof.zh.md)中的共球面和面积论证使用不同的布阵。

## 2　固定球的响应如何产生所需方向

固定半径 $a$ 后，先解原点处单球的真实散射问题。记出射散射场为 $s$。任意正波数下的存在性、外域唯一性和连续边界值的远区算子估计分别由[任意球阵定理](dirichlet.zh.md)和[固定阵列估计](../Passive/FixedDriver.lean)给出。

[OutsideScreen](../Passive/OutsideScreen.lean) 用环带上的 Green 配对表示远处的场。对包含单球的充分大闭球 $E$，[TestExtension](../Passive/TestExtension.lean) 先在局部解的限制子空间上用内估计控制配对，再用 Hahn–Banach 延拓为 $C(E)$ 上的有界复线性泛函 $F$。按径向出射核的归一化常数调整后，

$$
F\big(z\mapsto G_k(z-y)\big)=s(y)
$$

对足够远的 $y$ 成立。这里只要求泛函在所需检验函数上的取值。延拓本身可以不唯一。

令 $\mu(v)=F(z\mapsto e^{-ikv\cdot z})$。如果它在整个单位球面为零，那么离散 Runge 逼近使 $F$ 在上述远极点检验函数上也为零。这会使 $s$ 在外域远处恒为零，与[非空障碍的散射场不能在远处恒消失](../Passive/BallSignal.lean)矛盾。将方向归一化映射与连续函数代数的指数复合，可知 $w\mapsto\mu(w/|w|)$ 在穿孔实空间上实解析。$n\ge2$ 时这个空间连通，[解析延拓](../Passive/AngularMultiplier.lean)排除了任一非空开方向片上的恒零。

因此可以在任意指定方向附近选择 $\mu(v)\ne0$ 的单位向量。若 $H$ 是一小片方向的衰减平均波形，定义

$$
(\mathcal F H)(x)=F\big(z\mapsto H(x-z)\big).
$$

它仍在无穷远衰减。对平面波，$\mathcal F$ 正好乘以 $\mu(v)$。先选方向再选足够窄的方向片，在扩大了 $E$ 所需余量的观测区上控制平均误差，便可用 $\gamma\mathcal F H$ 逼近所需复振幅的平面波。$\gamma$ 是内部构造的参数，见 [screen_target](../Passive/SignalProfile.lean)。在 [SignalProfile](../Passive/SignalProfile.lean) 中，分母用的是 $F(\mathrm{plane}(-w))$。这是因为 $H(x-z)$ 的平面波因子为 $e^{ikw\cdot x}e^{-ikw\cdot z}$。入射波与最终物理解都没有外加倍数。

## 3　从独立球到精确耦合

把单球平移到 $y_i$ 时，对应入射的散射场变为 $p(y_i)s(x-y_i)$。以各个单球精确解之和作试探场时，自身球面的迹已经正确，剩下的误差完全来自其他球。这一步避开了对固定大小球使用小半径渐近式的风险。详见 [SoloTrial](../Passive/SoloTrial.lean)、[SoloControl](../Passive/SoloControl.lean) 和 [IndependentBalls](../Passive/IndependentBalls.lean)。

记 $\sigma=(n-1)/2$。对于强度参数 $h,t>0$，[PrescribedScale](../Passive/PrescribedScale.lean) 选取 $N=M^n$ 个中心和远区尺度 $L$，使

$$
h\,t\,L^\sigma=N.
$$

充分大的网格允许同时增大 $L$、中心间距和至观测区域的距离。核的远场渐近式、相位选取和有限平均误差给出所需波形的弱响应，见 [ScaledPole](../Passive/ScaledPole.lean) 和 [SensorCloud](../Passive/SensorCloud.lean)。把单球边界值差的远区界 $C|x-y|^{-\sigma}$ 按同一缩放求和，[SizeArray](../Passive/SizeArray.lean) 在观测区得到 $O(h)$ 的算子界。在各球表面，异球作用多出一个受控的无量纲行和因子。若观测算子界为 $C_*h$，该因子不超过 $K_*$，则迹残差算子范数至多 $C_* h K_*$。应先固定方向片与相位参数，得到 $C_*, K_*$，再减小 $h$。固定方向片、半径及频率之后，取 $h$ 充分小可将迹残差算子的范数压到任意给定正上限。

[RigidLayer](../Passive/RigidLayer.lean) 由此给出弱层。[SizeBudget](../Passive/SizeBudget.lean) 用压缩映射精确修复迹，再拼接有限多层。先让每层足够弱，再用多个副本恢复目标强度。由于目标强度可先除以整数副本数，可让单层强度正好等于其倒数。加入下一层时保留前一层，在更远处摆放同半径球，并把双向作用计入误差。指数形式的算子上界在有限次相加下封闭。最后由 [SizeRemote](../Passive/SizeRemote.lean) 和 [CommonSynthesis](../Passive/CommonSynthesis.lean) 得到实际波包逼近与导数控制。

误差能否随层数累积到失控，可以按 `Weak.reach` 中的参数直接核算。令 $M_0$ 是弱响应的常数，$\eta>0$ 是总误差额度，先取

$
\tau=\min\left\{\frac{1}{2},\frac{\eta/2}{(1+2M_0)e^{2M_0}}\right\}.
$

由弱响应取得 $\delta(\tau)>0$，再取整数 $L_0>1/\delta(\tau)$，使每层强度 $h=1/L_0$。这里 $L_0$ 计层数，和每一层的球数 $N$ 不同。修复后单层的两个预算参数为 $2M_0h$ 和 $(1+2M_0)\tau h$。合并时两个参数分别相加，[Budget.add](../Passive/SizeBudget.lean) 在每次选择更远的层时留出正裕量。因此用完 $L_0$ 层后，观测误差至多为

$
(1+2M_0)\tau e^{2M_0}+\eta/2 \le \eta.
$

这里用到每层波形在无穷远衰减，才能在下一层覆盖的区域压低先前的影响。球面迹由精确求解恢复。误差额度只用于观测区的目标场。

## 4　把逼近变成精确等式

逐个参数选取一个可行阵列并不能保证所选解连续。这里需要的是一族真实实验，其有限点导数随参数连续。

- [移动球阵](../Passive/MovingBalls.lean)证明平移协变性，包括无穷远射线方向的改变和入射相位。[Movable](../Passive/Movable.lean) 与 [MovingUnion](../Passive/MovingUnion.lean) 在紧参数集上控制移动边界的迹与两组阵列的相互作用，得到固定观测区上的连续依赖。
- 平移整个阵列一个向量 $z$，会将散射波形 $H(x)$ 变成 $p(z)H(x-z)$。对方向 $v$ 的平面波，这给出相位 $k(d-v)\cdot z$。可先把所需方向微调到 $v\ne d$。两项相反相位的和为 $2\cos\theta$，因而可以连续实现有界实系数所需的调制，见 [PhaseControl](../Passive/PhaseControl.lean)。[AddBalls](../Passive/AddBalls.lean) 用任意远处的弱扰动补足球数，随后仍要解完整耦合问题。
- 令 $\ell=\max(m,j)$，取所有局部解在 $S$ 上直到 $\ell$ 阶的有序导数表，作为有限维实向量空间 $E_0$。它是[实际取样映射的像](../Passive/CompatibleJets.lean)。对一组基逐个选取原像，在共同邻域上建立[线性提升](../Passive/SampleSection.lean)。于是有局部解族 $u_t$，其取样为 $z_0+t$，其中 $z_0$ 是目标的取样。若 $t$ 落在充分小的闭球 $\|t\|\le r$ 内，则 $u_t$ 在 $K$ 上至 $\ell$ 阶均与 $u$ 相差小于 $\varepsilon/2$。
- 用有限波包、连续系数和前述平移构造，在较大的邻域上作一致逼近。再用内估计传递到导数。[physical_family](../Passive/Experiments.lean) 给出真实场 $U_t$，至 $\ell$ 阶误差小于 $\min(r,\varepsilon/2)$，且取样 $Z(t)$ 连续。由于 $U_t$ 本身是局部解，$Z(t)\in E_0$。

现在闭球上的连续映射

$$
T(t)=t-(Z(t)-z_0)
$$

仍落在闭球内，因为它就是 $u_t$ 与 $U_t$ 的取样差。空间上的范数来自取样数组的最大范数，故每一坐标误差小于 $\min(r,\varepsilon/2)$ 就能推出范数不超过 $r$。由 [Brouwer.fixed_point](../Passive/BFBrouwer.lean) 存在 $t_*$ 满足 $Z(t_*)=z_0$。两次误差相加保证了整个 $K$ 上的精度。该不动点定理在库内由模二立方网格论证、紧性和闭球回缩证明，包含零维情形。[hit 和 interpolate](../Passive/ExactSamples.lean) 最后用外域唯一性把选出的解的结论传给同一实验的每个解。

## 5　哪些数据可以自由指定

只在有限点上要求精确匹配时，可以先在各点附近独立指定局部解。[PointSamples](../Passive/PointSamples.lean) 把它们放到两两分离的邻域上，再应用插值定理。

[interpolate_first](../Passive/FirstSamples.lean) 允许每个点的复数值和全部复梯度分量独立指定。相反，二阶数据已经受 $\sum_i\partial_i^2u=-k^2u$ 和混合导数交换约束。高阶结论针对实际局部解给出的数据，不宣称任意导数表都能实现。在冻结主证明中，取样空间直接取实际局部解的像。[单独补充](../tables/derivation.zh.md)给出有序列表的完整代数判据。除重排不变外，所有允许长度的列表 $w$ 都要满足 $\sum_i A(iiw)=-k^2 A(w)$，也包括 $w$ 为空且允许二阶导数的情形。有限点精确相等不能推出开集上的精确相等。

## 6　补集不连通时

任意紧集上，[packet_iff](../Passive/CommonSynthesis.lean) 刻画可在任意净空和任意公共半径下逼近的有序导数数据，恰是自由波包闭包。若只固定一个正净空，则需要[内球校正](cavity.zh.md)。[common_additions](../Passive/CommonAdditions.lean) 给出的次序是

$$
\forall\varepsilon>0\quad\exists A\quad\forall a>0\quad\forall R\in\mathbb R\quad\exists\text{实际实验}.
$$

内球阵 $A$ 必须合规，可以随精度改变。实验保留 $A$，每个新增球半径恰为 $a$，若新增球的球心为 $y$，则 $|y|>R+a$。对任意另一个球，设其球心和半径为 $z,r$，则 $|y-z|>R+a+r$。该间距不约束两只原有内球。这里也没有要求新增球必非空。[Adds 的定义](../Passive/EqualCoupling.lean)逐球要求这些条件。判据给出一个解见证。由外域唯一性与严格净空，在 $K$ 上各阶导数对同一实验的每个解都相同。

另一个与半径限制独立的推论是 [any_center_limits](../Passive/TranslatedShell.lean)。若非空有限障碍完全位于以 $c$ 为心、半径 $t>0$ 的闭球内，取 $r>t$。给定该障碍的物理解，其总场在 $t\le |x-c|\le r$ 上与所有自由波包闭包元素有共同的正函数值误差下界。这里允许内球面接触障碍，不能把厚球壳直接换成一个球面。
