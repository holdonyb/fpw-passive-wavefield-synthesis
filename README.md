# Passive local wavefield synthesis under one plane wave

**Lean proves local synthesis in every dimension $n\ge 2$ and at every finite derivative order.** Both analytic inputs have proofs. The [base theorem](Passive/Synthesis.lean) takes only the dimension bound.

Fix a positive wavenumber and a plane wave with a prescribed unit direction and amplitude one. Let $K$ be a nonempty compact set with connected complement, and let a $C^2 \cap C^m$ Helmholtz solution be defined on an open neighborhood of $K$. For any positive tolerance and clearance, one finite array of disjoint sound-soft balls gives a total field that approximates the target on all of $K$, including every requested coordinate derivative. The field has **exact zero exterior trace** and the scattered wave satisfies the uniform Sommerfeld radiation condition.

## Prescribed radius and exact interpolation

Fix any radius $a>0$ for every ball, without a restriction on $ka$. Keep the incident wave fixed. On a nonempty compact set $K$ with connected complement, take a classical $C^2$ Helmholtz solution on an open neighborhood. One finite array meets all three requirements.

- Approximate the target and all coordinate derivatives through order $m$ uniformly on $K$.
- Match its actual derivatives through order $j$, including the values, exactly on any finite $S\subseteq K$. The two orders are independent and $S$ may be empty.
- Exceed the prescribed clearance from $K$ and pairwise surface gap, with at least the prescribed number of balls.

The [main statement](Passive/ExactSamples.lean) requires existence, exterior uniqueness and the estimates for every solution of that experiment. The [derivation in Chinese](paper/fixedradius.zh.md) treats zeros of the single-ball response and the continuous family needed for exact matching. For finite samples alone, [values and full gradients](Passive/FirstSamples.lean) may be prescribed independently at each point. The [algebraic test for higher derivatives](tables/derivation.zh.md) has a separate review.

[Reproduce the four verification groups](review/README.md) with the [release checker](review/verify.py). The 1,996 main declarations, 30 additional results and 28 interface checks have a [per-name axiom inventory](review/axioms.json).

## The two analytic inputs

```lean
import Passive.Synthesis

open Passive

example (n m : ℕ) (hn : 2 ≤ n) :
    Nonempty (HerglotzApproximation n m) ∧
    Nonempty (PassiveRealization n m) ∧ LocalSynthesis n m :=
  analytic_inputs_and_synthesis n m hn
```

- [Discrete Runge approximation](paper/runge.zh.md) proves `Passive.Runge.herglotz`. One finite packet works for all points and all the prescribed derivatives.
- [Passive realization](paper/synthesis.zh.md) proves `Passive.Physical.realization`. Outgoing fields from distant arrays realize any prescribed packet to the required accuracy. A contraction solves the boundary equations exactly for each of the arrays constructed in this proof.
- `Passive.local_synthesis` combines the two constructions. It requires no assumption of exterior solvability, uniqueness or density.

## Exterior existence, uniqueness and holes

[Solvability for every prescribed array](Passive/Dirichlet.lean) holds for all $n\ge 2$ and $k>0$, including the empty array. `Passive.exterior_existence`, `Passive.exists_unique_scattering_solution` and `Passive.exterior_smooth` cover existence, uniqueness on the open exterior, and smoothness there. In the indexed formulation, [any continuous complex boundary data](Passive/TraceProblem.lean) are attained by an outgoing field. The [proof](paper/dirichlet.zh.md) does not require small radii, a nonresonance condition or a boundary derivative trace.

[Exterior uniqueness](Passive/Rellich.lean) holds for **every finite disjoint ball array** in dimension $n\ge 2$. Every outgoing homogeneous exterior solution with continuous zero trace vanishes. The proof needs no derivative trace or far-field expansion. For the problem produced by synthesis, `Passive.synthesis_every_solution` proves both existence and the requested error estimates for **every** solution of that problem.

For any compact $K$, including the empty set, [a clearance threshold depending only on $K$](Passive/Closure.lean) makes attainable limits equal to limits of finite plane-wave packets. The same characterization holds when approximation is required at every positive clearance. On every thick shell $0<a\le |x|\le b$ with $a<b$, [a smooth local target](Passive/FluxGap.lean) has a positive uniform value gap from every allowed sound-soft field, even if balls may enter the hole. See the [proof of these results](paper/exterior.zh.md).

At **any fixed positive clearance**, [Passive.Cavity.fixed_clearance](Passive/Cavity.lean) characterizes the attainable closure for every compact set and finite jet order. Fill all bounded complementary components. Permit disjoint closed balls in the filled set with the prescribed strict clearance from $K$. One can use either classical Helmholtz solutions on an open neighborhood of the filled set with those balls removed, with continuous zero trace from the exterior, or finite plane-wave sums with their unique outgoing correction. The inner balls may vary with accuracy. For each such field and every positive tolerance, a physical total field approximates it on $K$ to that tolerance while retaining those inner balls and placing all additional balls arbitrarily far away. The closure is independent of incident direction. The [proof](paper/cavity.zh.md) also establishes operator-norm decay of order $|x|^{-(n-1)/2}$ for outgoing responses to continuous data on each fixed array.

## Sharp clearance threshold

The [geometric criterion](Passive/SharpThreshold.lean) for equality of the two closures **for all frequencies, directions and orders** is that every point of the filled set lie within distance at most $b$ of $K$. Equality of distances excludes inner balls. If there is room for one, then at every sufficiently small positive frequency the physical closure is strictly larger at every order $m\ge1$ for every direction. Even [one physical experiment](Passive/PhysicalGap.lean) then has positive distance from all free-packet limits, simultaneously at every such order.

At **each** positive frequency there is a separate [value gap on shells](Passive/ExactShell.lean). For any nonempty prescribed array contained in $|x|\le t$, its total field cannot be uniformly approximated by free packets on $t\le |x|\le r$ with $0<t<r$. For example, for clearance $b$ use the unit ball and the shell from $b+2$ to $b+3$. The [proof](paper/sharp.zh.md) distinguishes this statement from the low-frequency result for general compact sets.

## Scope and correction

The original interfaces allowed a defective trace and an independent table of derivatives. Those claims of physical validation are withdrawn. The theorem uses the [corrected definitions](Passive.lean) unchanged since `41cf8ad`. See the [scope and regressions](FORMALIZATION_STATUS.md) and [counterexamples to removing hypotheses](UNCONDITIONAL_BOUNDARY.md).

The [research manuscript](paper/proof.zh.md) and its [HTML version](paper/proof.zh.html) also discuss centers on a common sphere, surface area bounds and the Sobolev trace formulation in Section 9.3. The prescribed-radius construction permits several layers. Those further restrictions and numerical complexity guarantees lie outside this result.

## Verification

Use Lean 4.31.0 and the locked Mathlib dependencies. From this repository run

```powershell
pwsh -NoProfile -File ./verify.ps1
pwsh -NoProfile -File ./replay-clean.ps1
```

The first command runs Lake and the declaration audit. The second compiles the project into a fresh output directory with `lean -j 1`, reusing only compiled dependency packages. Pass `-MathlibCacheRoot <path>` when the package outputs live outside `.lake/packages`. Both check the source and the axiom dependencies. See the [verification log](VERIFICATION_LOG.md) and [中文说明](README.zh.md).

To replay the supplement and both sets of interface checks, use Python 3.9+ and the fresh output directory printed by the second command. Replace the path below with that directory. The `--fresh` flag runs the Lean kernel checker on all four groups.

```powershell
python review/verify.py --base path/to/clean-replay --fresh
```
