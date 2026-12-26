# 任意给定球阵的外域解

设 $n\ge 2$、$k>0$。提前给定有限个两两不交的闭球，球心 $c_i$、半径 $a_i>0$。允许列表为空。记 $\Omega$ 为所有闭球之外的开集。

1. 在第 $i$ 个球面的单位向量坐标上任取复连续函数 $q_i$。存在一个场 $w$，在 $\Omega$ 内光滑，解 $(\Delta+k^2)w=0$，满足一致的 Sommerfeld 条件，从外域趋向各球面时以 $q_i$ 为连续迹。任意两个这样的解在 $\Omega$ 内相等。见 [solve_data、trace_unique](../Passive/TraceProblem.lean)。
2. 取 $q_i(u)=-p(c_i+a_i u)$，其中 $p(x)=e^{ikd\cdot x}$，$|d|=1$。$p+w$ 给出原始外部 Dirichlet 问题的总场。[Dirichlet](../Passive/Dirichlet.lean) 证明每个原问题都存在解，在外域唯一，且所有解在外域光滑。定理也覆盖任意大的半径、极小的正间隙和内域共振频率。没有对内部延拓施加唯一性条件。

## 一　把满射问题交给对偶空间

记 $\mu$ 为单位球面上的均匀概率测度，$X$ 为各球面的连续复函数空间之积，取最大范数。使用复双线性配对

$$
 [f,g]=\sum_i\int f_i(u)g_i(u)\,d\mu(u).
$$

令 $D\subset X$ 为所有上述光滑出射解的迹组成的子空间。证明分两步。先把每个消灭 $D$ 的代数线性泛函化成与连续函数的配对。再用位势理论证明这些函数只能是零。这样不需要事先证明 $D$ 闭，也不需要某个特定层势表示在每个频率上可逆。

[Paired](../Passive/Paired.lean) 的条件可写成如下形式。设有算子 $T$ 满足 $(I+T)X\subset D$。任给 $\delta>0$，有两个 Lipschitz 常数不超过 $\delta$ 的映射 $V,W:X\to X$，满足

$$
 [Vx,y]=[x,Wy],\qquad
 \forall L\in X^\#\ \exists z_L\in X\ \forall x\in X,\quad
 L(Tx-Vx)=[x,z_L].
$$

这里 $X^\#$ 是代数对偶。取 $\delta=1/2$。若 $L$ 消灭 $D$，解 $g+Wg=z_L$，则

$$
 [x+Vx,g]=[x,z_L]=L(Tx-Vx)=-L(x+Vx).
$$

$X$ 完备，求解 $g=z_L-Wg$ 和 $x=y-Vx$ 都只需压缩映射原理。因此对每个 $y$ 有 $L(y)=-[y,g]$。若所有满足 $[D,g]=0$ 的 $g$ 均为零，则 $D=X$，因为任何真子空间都存在非零的代数消灭泛函。

## 二　构造包含在迹空间内的一族数据

取[径向出射解](../Passive/Radial.lean) $F$，归一化为 $r^{n-1}F'(r)\to-1$。固定半径 $a$。令

$$
 A(t)=-(at)^{n-1}F'(at),\qquad
 B(t)=
 \begin{cases}
 (n-2)(at)^{n-2}F(at)-A(t),&n\ge3,\\
 1-A(t),&n=2 .
 \end{cases}
$$

这两个函数在 $t=0$ 处连续补为 $1,0$。由[径向流的 Wronskian 恒等式](../Passive/Shell.lean)，正实轴上 $F$ 没有零点。因此二维公式中的 $F(a)^{-1}$ 对每个半径都有意义。

用[合成证明](synthesis.zh.md)已验证的单球组合势，将每个密度 $f_i$ 映到一个出射场。取它们的和。在本球面取外迹，得到恒等项 $f_i$ 和核

$$
 \frac{B(|v-u|)}{|v-u|^{n-2}}
$$

产生的余项。对角点的约定与原 [traceError](../Passive/PhysData.lean) 一致。异球之间的核连续，因为两闭球严格分离。余项和异球作用之和即 $T$。[TraceSpace](../Passive/TraceSpace.lean) 给出 $(I+T)X\subset D$。

- 连续核 $K(v,u)$ 对 $v$ 作有限连续单位分解，近似为 $\sum_j b_j(v)K(v_j,u)$。有限秩部分被任意线性泛函作用后，仍是对某个连续密度的配对。余核及其转置的算子范数均由余核的一致范数控制。Fubini 只用来交换连续核上的积分。见 [DualKernel](../Passive/DualKernel.lean) 和 [KernelRange](../Passive/KernelRange.lean)。
- 对本球余核，把分母中的距离 $t$ 改成 $\max(t,\rho)$，得到对称连续核。截断误差由 $\sup_{0\le t\le\rho}|B(t)|$ 乘弱奇异核 $t^{2-n}$ 控制。该弱核在球面上的积分至多一。因此这些算子以算子范数收敛。对称性使余项也满足双线性配对关系。见 [SelfKernel](../Passive/SelfKernel.lean)。
- 分别对有限个矩阵项使用上述构造，把总误差预算分给每一项，得到第一节所需的 $V,W$。这一步对 $T$ 的范数没有小量条件。

### 为什么不能把包含关系直接改成可逆性

单看三维的一个球就能检验这个区别。取 $F(r)=e^{ikr}/r$，密度恒等于一，$r=|x-c|>a$，$t=ka$。球面平均为

$$
 Z(a)=\frac12\int_{-1}^1
 F\!\left(\sqrt{r^2+a^2-2ra s}\right)\,ds
 =\frac{e^{ikr}}r\,\frac{\sin t}{t}.
$$

第二个等号来自把根号内的距离作为积分变量。对 $a$ 求导等于在势核上取负的场点方向导数 $-D_u$。由[组合势的系数](../Passive/PhysPole.lean)，对应的场为

$$
 2a^2Z'(a)+aZ(a)=\frac{a e^{ikr}}r\left(2\cos t-\frac{\sin t}{t}\right).
$$

括号在 $t\downarrow0$ 时趋于一，在 $\pi/2$ 处为负，故存在一个正半径使该非零密度生成恒零外场。这个书面例子说明，这一表示的迹算子可以有核。下文用所有可达迹检验泛函。

## 三　用孔内点源检验消灭泛函

设 $[D,g]=0$。若 $y$ 在任一球的内部，$x\mapsto F(|x-y|)$ 是外域光滑出射场，其迹属于 $D$。由对称性得

$$
 U(y)=\sum_i\int g_i(u)F(|y-c_i-a_i u|)\,d\mu(u)=0 .
$$

这是在每一个开球内的等式。[SingleField](../Passive/SingleField.lean) 还说明这些单层势在各自球面以外光滑、满足方程，且在无穷远出射。球面处的积分值不必用于定义迹。

固定一个球，暂略下标。对 $|x|>1$ 令 $h=1/|x|$、$x'=h^2x$。球面上的任一点 $u$ 满足

$$
 |x'|=h,\qquad |x'-u|=h|x-u|.
$$

写 $\rho=|x-u|$，$x$ 接近单位向量 $v$ 时有 $1/2\le h<1$、$0<\rho\le3$。由 $A$ 在 $[0,3]$ 有界，对径向函数作一次均值估计，得到

$$
 |F(a\rho)-F(ah\rho)|\le C(1-h)\rho^{2-n}.
$$

因此同一球的单层势在 $y=c+ax$、$y'=c+ax'$ 之差趋零。其余各项在 $c+av$ 附近光滑。由 $U(y')=0$，$U$ 从外侧连续趋零。这一论证允许任意外侧逼近方式，也覆盖二维的对数奇性。见 [MirrorPoint](../Passive/MirrorPoint.lean) 和 [MirrorValue](../Passive/MirrorValue.lean)。

把 $U$ 在闭球内补零，不改变开外域上的导数和无穷远的辐射条件。现在可以使用[齐次外域唯一性](exterior.zh.md)，得到 $U$ 在整个外域恒为零。这个应用没有假设外域存在性。见 [AnnihilatorField](../Passive/AnnihilatorField.lean)。

## 四　只取两侧导数的差

仍固定这个球。设 $S$ 是它对 $U$ 的贡献，$R=U-S$ 为其余各项。对场 $w$ 定义

$$
 L_x w=2a^{n-2}\,D_{ax} w(c+ax),\qquad
 J_x w=h^{n-2}L_{x'}w-L_xw .
$$

设 $P=(|x|^2-1)\rho^{-n}$、$W=\rho^{2-n}$，$f_u(y)=F(|y-c-au|)$。径向微分和反演恒等式给出

$$
 L_x f_u=-(P+W)A(\rho),\qquad
 h^{n-2}L_{x'}f_u=(P-W)A(h\rho).
$$

第一式使用 $2(|x|^2-x\cdot u)=(|x|^2-1)+\rho^2$。第二式使用反演后 $P$ 乘 $h^{n-2}$ 变为 $-P$，$W$ 乘同一因子变回 $W$。相减并积分，得

$$
 J_x S-2\int P A(\rho)g(u)\,d\mu(u)
  =\int (P-W)\big(A(h\rho)-A(\rho)\big)g(u)\,d\mu(u).
$$

右侧模长不超过 $2\|g\|_\infty\sup_u|A(h\rho)-A(\rho)|$，因为 $P,W$ 都非负且积分至多一。一致连续性使上式右端趋零。[球面 Poisson 极限](../Passive/Sphere.lean) 和 $A(0)=1$ 给出 $J_xS\to 2g(v)$。见 [MirrorSlope](../Passive/MirrorSlope.lean) 和 [JumpLimit](../Passive/JumpLimit.lean)。

另一方面，外侧和内侧的两点各有开邻域使 $U=0$，所以 $J_x S=-J_x R$。$R$ 在 $c+av$ 的邻域光滑，故此差趋零。外侧滤子非平凡，因此 $g(v)=0$。逐球逐点应用，配合第一节的代数论证，得到全部连续数据的存在性。全程无需分别构造两个单侧法导数迹。

## 五　回到原定义

任意有限列表用其下标集索引。两球若满足 $|c_i-c_j|\le a_i+a_j$，按 $a_i:a_j$ 内分两球心线段的点就同时属于两个闭球，故原来的不交条件足以给出严格的球心间距。将列表转换为索引族保留每个球与同一个开外域，包括空列表情形。

取开头第 2 条规定的消去入射波的边界数据，在外域设总场 $p+w$，在闭障碍上补零。全空间的散射场定义为该总场减 $p$。这样原定义要求的全空间分解处处成立。在外域附近散射场局部就是 $w$，故保留方程、光滑性和辐射条件。最后用已经证明的外域唯一性把光滑性转移给所有原问题的解。

~~~lean
import Passive.Dirichlet

open Passive

example (n : ℕ) (hn : 2 ≤ n) (P : ExternalDirichletProblem n) :
    ExternalDirichletExistence P ∧ RellichUnique P :=
  ⟨exterior_existence hn P, exterior_unique hn P⟩
~~~

这一结果只断言存在性、外域唯一性及正则性。合成问题还需根据目标选出球阵并控制误差，这由[局部合成定理](../Passive/Synthesis.lean)另行完成。

[固定净空下的近似问题](cavity.zh.md)还需响应的稳定性。固定球阵后，外域紧集上的值以及远区乘以 $|x|^{(n-1)/2}$ 的值都由连续边值的最大范数控制。证明见[有界点值](../Passive/BoundedResponse.lean)与[一致有界性](../Passive/FixedDriver.lean)。
