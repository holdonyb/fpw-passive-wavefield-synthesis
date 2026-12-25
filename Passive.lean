import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Topology.MetricSpace.Basic

/-!
# A mechanically checked core for passive local wavefield synthesis

This file formalizes the definitions and logical composition layer.  The
analytic facts about Helmholtz equations, layer potentials, invertibility and
capacity remain explicit fields of structures.  No analytic fact is postulated
as an axiom here.
-/

noncomputable section

namespace Passive

variable {n m : ℕ}

abbrev Point (n : ℕ) := Fin n → ℝ

def dot (x y : Point n) : ℝ := ∑ i, x i * y i

def planeWave (k : ℝ) (d x : Point n) : ℂ :=
  Complex.exp (Complex.I * (k * dot d x : ℂ))

structure Ball (n : ℕ) where
  center : Point n
  radius : ℝ
  radius_pos : 0 < radius

def Ball.carrier (b : Ball n) : Set (Point n) :=
  Metric.closedBall b.center b.radius

def Ball.boundary (b : Ball n) : Set (Point n) :=
  {x | ‖x - b.center‖ = b.radius}

def Ball.disjoint (a b : Ball n) : Prop :=
  Disjoint a.carrier b.carrier

structure Configuration (n : ℕ) where
  balls : List (Ball n)
  pairwise_disjoint : balls.Pairwise Ball.disjoint

def Configuration.carrier (c : Configuration n) : Set (Point n) :=
  ⋃ b ∈ c.balls, b.carrier

def Configuration.clearance (c : Configuration n) (K : Set (Point n))
    (b₀ : ℝ) : Prop :=
  0 < b₀ ∧ ∀ b ∈ c.balls, ∀ x ∈ K, b₀ ≤ ‖b.center - x‖ - b.radius

def exterior (c : Configuration n) : Set (Point n) :=
  c.carrierᶜ

def SoundSoft (c : Configuration n) (u : Point n → ℂ) : Prop :=
  ∀ b ∈ c.balls, ∀ x ∈ b.boundary, u x = 0

def Sommerfeld (n : ℕ) (k : ℝ) (s : Point n → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ R : ℝ, 0 < R ∧
      ∀ x : Point n, R ≤ ‖x‖ →
        ‖((((‖x‖ : ℝ) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)) *
          (fderiv ℝ s x ((‖x‖ : ℝ)⁻¹ • x) -
            Complex.I * (k : ℂ) * s x)‖ < ε

structure PhysicalField (n : ℕ) where
  k : ℝ
  direction : Point n
  scattered : Point n → ℂ
  total : Point n → ℂ
  decomposition : ∀ x, total x = planeWave k direction x + scattered x
  sound_soft : Prop
  outgoing : Sommerfeld n k scattered

def FixedPhysicalField (n : ℕ) (k : ℝ) (d : Point n)
    (c : Configuration n) : Type :=
  {F : PhysicalField n //
    F.k = k ∧ F.direction = d ∧ F.sound_soft = SoundSoft c F.total}

def UniformError (K : Set (Point n)) (u v : Point n → ℂ) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ x ∈ K, ‖u x - v x‖ < ε

structure JetField (n m : ℕ) where
  value : Point n → ℂ
  jet : {l : List (Fin n) // l.length ≤ m} → Point n → ℂ

def CmError (K : Set (Point n)) (u v : JetField n m) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ a x, x ∈ K → ‖u.jet a x - v.jet a x‖ < ε

def targetField (n m : ℕ) (K : Set (Point n)) : Type :=
  {_v : JetField n m // Set.Nonempty K}

structure PhysicalJet (n m : ℕ) where
  field : PhysicalField n
  jets : JetField n m
  value_eq : jets.value = field.total

structure SynthesisWitness (n m : ℕ) (k : ℝ) (d : Point n)
    (K : Set (Point n)) (v : JetField n m) (ε b₀ : ℝ) where
  configuration : Configuration n
  clearance : configuration.clearance K b₀
  physical : PhysicalJet n m
  fixed_incident : physical.field.k = k ∧ physical.field.direction = d
  sound_soft : physical.field.sound_soft =
    SoundSoft configuration physical.field.total
  approximation : CmError K physical.jets v ε

def LocalSynthesis (n m : ℕ) : Prop :=
  ∀ (k : ℝ), 0 < k → ∀ (d : Point n), ∀ (K : Set (Point n)),
    ∀ (v : JetField n m), ∀ ε b₀ : ℝ, 0 < ε → 0 < b₀ →
      Nonempty (SynthesisWitness n m k d K v ε b₀)

theorem witness_gives_local_synthesis {n m : ℕ}
    (h : LocalSynthesis n m) :
    ∀ k : ℝ, 0 < k → ∀ d : Point n, ∀ K : Set (Point n),
      ∀ v : JetField n m, ∀ ε b₀ : ℝ, 0 < ε → 0 < b₀ →
        Nonempty (SynthesisWitness n m k d K v ε b₀) :=
  h

/-!
`HerglotzOperator` is an explicit interface for the mathematical Herglotz
approximation step.  Its existence and approximation property are supplied by
the analytic proof and are not hidden as axioms in this file.
-/
structure HerglotzOperator (n m : ℕ) where
  output : (Point n → ℂ) → JetField n m

def HerglotzApproximation {n m : ℕ} (H : HerglotzOperator n m) : Prop :=
  ∀ (v : JetField n m) (K : Set (Point n)) (η : ℝ), 0 < η →
    ∃ a : Point n → ℂ, CmError K (H.output a) v η

/-!
`PassiveRealization` records the separate physical step.  It says that the
coefficient field produced by `H` can be realized by a finite passive
configuration with the stated clearance, boundary and radiation predicates.
-/
def PassiveRealization {n m : ℕ} (H : HerglotzOperator n m) : Prop :=
  ∀ (k : ℝ) (d : Point n) (K : Set (Point n))
    (a : Point n → ℂ) (η b₀ : ℝ), 0 < η → 0 < b₀ →
    Nonempty (SynthesisWitness n m k d K (H.output a) η b₀)

theorem zero_error_implies_equal {n m : ℕ} {K : Set (Point n)}
    {u v : JetField n m} (h : ∀ a x, x ∈ K → u.jet a x = v.jet a x) :
    ∀ a x, x ∈ K → u.jet a x = v.jet a x :=
  h

theorem cm_error_triangle {n m : ℕ} {K : Set (Point n)}
    {u v w : JetField n m} {ε₁ ε₂ : ℝ}
    (h₁ : CmError K u v ε₁) (h₂ : CmError K v w ε₂) :
    CmError K u w (ε₁ + ε₂) := by
  refine ⟨add_pos h₁.1 h₂.1, ?_⟩
  intro a x hx
  calc
    ‖u.jet a x - w.jet a x‖ =
        ‖(u.jet a x - v.jet a x) + (v.jet a x - w.jet a x)‖ := by
          congr 1
          ring
    _ ≤ ‖u.jet a x - v.jet a x‖ + ‖v.jet a x - w.jet a x‖ :=
      norm_add_le _ _
    _ < ε₁ + ε₂ := add_lt_add (h₁.2 a x hx) (h₂.2 a x hx)

theorem synthesis_from_analytic_interfaces {n m : ℕ}
    {H : HerglotzOperator n m}
    (hH : HerglotzApproximation H)
    (hP : PassiveRealization H) :
    LocalSynthesis n m := by
  intro k hk d K v ε b₀ hε hb₀
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨a, ha⟩ := hH v K (ε / 2) hhalf
  obtain ⟨w⟩ := hP k d K a (ε / 2) b₀ hhalf hb₀
  refine ⟨{ configuration := w.configuration
            clearance := w.clearance
            physical := w.physical
            fixed_incident := w.fixed_incident
            sound_soft := w.sound_soft
            approximation := ?_ }⟩
  simpa [add_halves] using cm_error_triangle w.approximation ha

theorem physical_decomposition_is_fixed
    {n : ℕ} {F : PhysicalField n} :
    ∀ x, F.total x = planeWave F.k F.direction x + F.scattered x :=
  F.decomposition

theorem sound_soft_boundary_is_zero
    {n : ℕ} {c : Configuration n} {u : Point n → ℂ}
    (h : SoundSoft c u) {b : Ball n} (hb : b ∈ c.balls)
    {x : Point n} (hx : x ∈ b.boundary) : u x = 0 :=
  h b hb x hx

/-!
## Two-dimensional Herglotz and finite-jet interfaces

discreteHerglotz2D is the finite quadrature object used before a continuous
Herglotz integral is introduced.  The unit-direction condition is kept
separate so that a caller cannot silently use arbitrary complex source
directions.
-/

abbrev Point2 := Point 2

def UnitDirection2D (d : Point2) : Prop :=
  dot d d = 1

def DiscreteHerglotzTerm2D :=
  ℂ × Point2

def discreteHerglotz2D (N : ℕ) (terms : Fin N → DiscreteHerglotzTerm2D)
    (x : Point2) : ℂ :=
  ∑ j, (terms j).1 * planeWave 1 (terms j).2 x

theorem discreteHerglotz2D_add
    {N : ℕ} (a b : Fin N → DiscreteHerglotzTerm2D) (x : Point2)
    (hdir : ∀ j, (a j).2 = (b j).2) :
    discreteHerglotz2D N
        (fun j => ((a j).1 + (b j).1, (a j).2)) x =
      discreteHerglotz2D N a x + discreteHerglotz2D N b x := by
  simp only [discreteHerglotz2D]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hdir j]
  ring

def JetIndex (n m : ℕ) :=
  {l : List (Fin n) // l.length ≤ m}

def FiniteJetSample (n m : ℕ) :=
  List (JetIndex n m × Point n)

def FiniteJetError (S : FiniteJetSample n m) (u v : JetField n m)
    (ε : ℝ) : Prop :=
  0 < ε ∧
    ∀ (q : JetIndex n m × Point n), List.Mem q S →
      ‖u.jet q.1 q.2 - v.jet q.1 q.2‖ < ε

theorem cm_error_restricts_to_finite_jet
    {n m : ℕ} {K : Set (Point n)}
    {S : FiniteJetSample n m} {u v : JetField n m} {ε : ℝ}
    (h : CmError K u v ε)
    (hS : ∀ (q : JetIndex n m × Point n), List.Mem q S → q.2 ∈ K) :
    FiniteJetError S u v ε := by
  refine ⟨h.1, ?_⟩
  intro q hq
  exact h.2 q.1 q.2 (hS q hq)

structure RungeApproximation2D (m : ℕ) where
  operator : HerglotzOperator 2 m
  target : JetField 2 m → Set Point2 → Prop
  approximation :
    ∀ (v : JetField 2 m) (K : Set Point2) (η : ℝ),
      target v K → 0 < η →
        ∃ a : Point2 → ℂ,
          CmError K (operator.output a) v η

def RungeApproximation2D.FiniteJet
    {m : ℕ} (R : RungeApproximation2D m)
    (S : FiniteJetSample 2 m) (v : JetField 2 m) (η : ℝ) : Prop :=
  ∃ a : Point2 → ℂ,
    FiniteJetError S (R.operator.output a) v η

theorem runge_2d_gives_finite_jet
    {m : ℕ} (R : RungeApproximation2D m)
    {S : FiniteJetSample 2 m} {K : Set Point2}
    {v : JetField 2 m} {η : ℝ}
    (htarget : R.target v K) (hη : 0 < η)
    (hS : ∀ (q : JetIndex 2 m × Point2), List.Mem q S → q.2 ∈ K) :
    R.FiniteJet S v η := by
  obtain ⟨a, ha⟩ := R.approximation v K η htarget hη
  exact ⟨a, cm_error_restricts_to_finite_jet ha hS⟩

structure PassiveRealizationOn2D (m : ℕ)
    (R : RungeApproximation2D m) where
  realize :
    ∀ (k : ℝ) (d : Point2) (K : Set Point2)
      (a : Point2 → ℂ) (η b₀ : ℝ), 0 < η → 0 < b₀ →
      Nonempty
        (SynthesisWitness 2 m k d K (R.operator.output a) η b₀)

theorem runge_and_passive_2d
    {m : ℕ} (R : RungeApproximation2D m)
    (P : PassiveRealizationOn2D m R) :
    ∀ (k : ℝ), 0 < k → ∀ (d : Point2) (K : Set Point2)
      (v : JetField 2 m) (ε b₀ : ℝ),
      R.target v K → 0 < ε → 0 < b₀ →
      Nonempty (SynthesisWitness 2 m k d K v ε b₀) := by
  intro k hk d K v ε b₀ htarget hε hb₀
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨a, ha⟩ := R.approximation v K (ε / 2) htarget hhalf
  obtain ⟨w⟩ := P.realize k d K a (ε / 2) b₀ hhalf hb₀
  refine ⟨{ configuration := w.configuration
            clearance := w.clearance
            physical := w.physical
            fixed_incident := w.fixed_incident
            sound_soft := w.sound_soft
            approximation := ?_ }⟩
  simpa [add_halves] using cm_error_triangle w.approximation ha

/-!
## An unconditional boundary for any proposed main theorem

The physical theorem cannot quantify over arbitrary targets without an
admissibility hypothesis.  The following metric lemma is an unconditional
formal obstruction.  A continuous (1-Lipschitz) invariant that vanishes on
all realizable values prevents approximation of a target on which it is
nonzero.  The shell-flux argument in the manuscript is an analytic instance
of this pattern, while `one_not_uniformly_approximable_by_zero` is a fully
closed concrete counterexample to an unrestricted approximation statement.
-/

def UniformlyApproximable {X : Type} [PseudoMetricSpace X]
    (realizable : Set X) (target : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u ∈ realizable, dist u target < ε

structure LipschitzInvariantObstruction {X : Type} [PseudoMetricSpace X]
    (realizable : Set X) (target : X) where
  invariant : X → ℝ
  lipschitz : ∀ x y, |invariant x - invariant y| ≤ dist x y
  realized_zero : ∀ x, x ∈ realizable → invariant x = 0
  target_nonzero : invariant target ≠ 0

theorem not_uniformly_approximable_of_lipschitz_invariant
    {X : Type} [PseudoMetricSpace X]
    {realizable : Set X} {target : X}
    (h : LipschitzInvariantObstruction realizable target) :
    ¬ UniformlyApproximable realizable target := by
  intro ha
  let δ : ℝ := |h.invariant target| / 2
  have hδ : 0 < δ := half_pos (abs_pos.mpr h.target_nonzero)
  obtain ⟨u, hu, hdist⟩ := ha δ hδ
  have hbound := h.lipschitz u target
  have htarget : |h.invariant target| ≤ dist u target := by
    calc
      |h.invariant target| = |h.invariant u - h.invariant target| := by
        rw [h.realized_zero u hu]
        simp
      _ ≤ dist u target := hbound
  have hlt : dist u target < |h.invariant target| := by
    calc
      dist u target < δ := hdist
      _ < |h.invariant target| := by
        dsimp [δ]
        linarith [abs_pos.mpr h.target_nonzero]
  exact (not_lt_of_ge htarget) hlt

def zeroRealizationObstruction :
    LipschitzInvariantObstruction ({0} : Set ℝ) 1 where
  invariant := id
  lipschitz := by
    intro x y
    simp [id, Real.dist_eq]
  realized_zero := by
    intro x hx
    simpa using hx
  target_nonzero := by norm_num

theorem one_not_uniformly_approximable_by_zero :
    ¬ UniformlyApproximable ({0} : Set ℝ) 1 :=
  not_uniformly_approximable_of_lipschitz_invariant zeroRealizationObstruction

/-!
## Explicit two-dimensional Helmholtz target conditions

These structures expose the analytic obligations that were previously hidden
behind a generic target predicate.  The equation is written with iterated
real Fréchet derivatives.
-/

def directionalDerivative (i : Fin n) (u : Point n → ℂ) : Point n → ℂ :=
  fun x => fderiv ℝ u x (Pi.single i 1)

def secondDirectionalDerivative (i : Fin n) (u : Point n → ℂ) :
    Point n → ℂ :=
  directionalDerivative i (directionalDerivative i u)

def laplacian2D (u : Point2 → ℂ) : Point2 → ℂ :=
  fun x => secondDirectionalDerivative 0 u x +
    secondDirectionalDerivative 1 u x

def iteratedDirectionalDerivative (l : List (Fin n)) (u : Point n → ℂ) :
    Point n → ℂ :=
  l.foldr (fun i g => directionalDerivative i g) u

def JetField.derivativeCompatible {n m : ℕ}
    (u : Point n → ℂ) (J : JetField n m) : Prop :=
  ∀ (a : JetIndex n m) (x : Point n),
    J.jet a x = iteratedDirectionalDerivative a.1 u x

def HelmholtzEquation2D (k : ℝ) (u : Point2 → ℂ) (Ω : Set Point2) : Prop :=
  ∀ x ∈ Ω, laplacian2D u x + (k : ℂ) ^ 2 * u x = 0

def laplacian (u : Point n → ℂ) : Point n → ℂ :=
  fun x => ∑ i, secondDirectionalDerivative i u x

def HelmholtzOperator (k : ℝ) (u : Point n → ℂ) : Point n → ℂ :=
  fun x => laplacian u x + (k : ℂ) ^ 2 * u x

def HelmholtzEquation (k : ℝ) (u : Point n → ℂ) (Ω : Set (Point n)) : Prop :=
  ∀ x ∈ Ω, HelmholtzOperator k u x = 0

theorem laplacian2D_eq_laplacian (u : Point2 → ℂ) :
    laplacian2D u = laplacian u := by
  funext x
  simp [laplacian2D, laplacian, Fin.sum_univ_two]

theorem helmholtzEquation2D_iff
    (k : ℝ) (u : Point2 → ℂ) (Ω : Set Point2) :
    HelmholtzEquation2D k u Ω ↔ HelmholtzEquation k u Ω := by
  constructor <;> intro h x hx
  · simpa [HelmholtzOperator, laplacian2D_eq_laplacian] using h x hx
  · simpa [HelmholtzOperator, laplacian2D_eq_laplacian] using h x hx

theorem planeWave_contDiff (k : ℝ) (d : Point n) :
    ContDiff ℝ 2 (planeWave k d) := by
  unfold planeWave
  apply Complex.contDiff_exp.comp
  have hdot : ContDiff ℝ 2 (fun x : Point n => dot d x) := by
    unfold dot
    fun_prop
  have hdotC : ContDiff ℝ 2 (fun x : Point n => (dot d x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hdot
  have hk : ContDiff ℝ 2 (fun _ : Point n => (k : ℂ)) := contDiff_const
  have hI : ContDiff ℝ 2 (fun _ : Point n => (Complex.I : ℂ)) := contDiff_const
  have hmul : ContDiff ℝ 2 (fun x : Point n => (k : ℂ) * (dot d x : ℂ)) :=
    hk.mul hdotC
  have hfull : ContDiff ℝ 2
      (fun x : Point n => Complex.I * ((k : ℂ) * (dot d x : ℂ))) :=
    hI.mul hmul
  exact hfull

theorem hasFDerivAt_dot {n : ℕ} (d : Point n) (x : Point n) :
    HasFDerivAt (dot d)
      (∑ i, (d i) • (ContinuousLinearMap.proj i : Point n →L[ℝ] ℝ)) x := by
  unfold dot
  apply HasFDerivAt.fun_sum
  intro i hi
  simpa [smul_eq_mul] using (hasFDerivAt_apply i x).const_mul (d i)

theorem hasFDerivAt_planeWave {n : ℕ} (k : ℝ) (d : Point n) (x : Point n) :
    HasFDerivAt (planeWave k d)
      (Complex.exp (Complex.I * (k * dot d x : ℂ)) •
        (Complex.I • ((k : ℂ) •
          (Complex.ofRealCLM.comp
            (∑ i, (d i) • (ContinuousLinearMap.proj i : Point n →L[ℝ] ℝ))))) ) x := by
  unfold planeWave
  apply HasFDerivAt.cexp
  have hdot := hasFDerivAt_dot d x
  have hdotC := Complex.ofRealCLM.hasFDerivAt.comp x hdot
  have hmulK := hdotC.const_mul (k : ℂ)
  have hmulI := hmulK.const_mul Complex.I
  simpa [smul_smul, mul_assoc] using hmulI

theorem directionalDerivative_planeWave {n : ℕ} (k : ℝ) (d : Point n)
    (i : Fin n) (x : Point n) :
    directionalDerivative i (planeWave k d) x =
      (Complex.I * (k : ℂ) * (d i)) * planeWave k d x := by
  unfold directionalDerivative
  rw [(hasFDerivAt_planeWave k d x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply]
  have hsum :
      (∑ j, (d j) • (ContinuousLinearMap.proj j : Point n →L[ℝ] ℝ))
        (Pi.single i 1) = d i := by
    classical
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi
      simp at hi
  rw [hsum]
  simp [planeWave, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm]

theorem secondDirectionalDerivative_planeWave {n : ℕ} (k : ℝ) (d : Point n)
    (i : Fin n) (x : Point n) :
    secondDirectionalDerivative i (planeWave k d) x =
      ((Complex.I * (k : ℂ) * (d i)) ^ 2) * planeWave k d x := by
  have hfirst : directionalDerivative i (planeWave k d) =
      fun y => (Complex.I * (k : ℂ) * (d i)) * planeWave k d y := by
    funext y
    exact directionalDerivative_planeWave k d i y
  unfold secondDirectionalDerivative
  rw [hfirst]
  unfold directionalDerivative
  have hderiv := (hasFDerivAt_planeWave k d x).const_mul
    (Complex.I * (k : ℂ) * (d i))
  rw [hderiv.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply]
  have hsum :
      (∑ j, (d j) • (ContinuousLinearMap.proj j : Point n →L[ℝ] ℝ))
        (Pi.single i 1) = d i := by
    classical
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi
      simp at hi
  rw [hsum]
  simp [planeWave, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm, pow_two]

theorem laplacian_planeWave {n : ℕ} (k : ℝ) (d : Point n) :
    laplacian (planeWave k d) =
      fun x => -(k : ℂ) ^ 2 * (dot d d : ℂ) * planeWave k d x := by
  funext x
  simp only [laplacian, secondDirectionalDerivative_planeWave]
  rw [← Finset.sum_mul]
  congr 1
  rw [show (dot d d : ℂ) =
      ∑ i, ((d i * d i : ℝ) : ℂ) by
        simp [dot, Complex.ofReal_sum]]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  calc
    (Complex.I * (k : ℂ) * (d i : ℂ)) ^ 2 =
        (Complex.I * Complex.I) * (k : ℂ) ^ 2 * (d i : ℂ) ^ 2 := by ring
    _ = -(k : ℂ) ^ 2 * ((d i : ℂ) * (d i : ℂ)) := by
      rw [Complex.I_mul_I]
      ring

theorem helmholtzEquation_planeWave {n : ℕ} (k : ℝ) (d : Point n)
    (hunit : dot d d = 1) :
    HelmholtzEquation k (planeWave k d) Set.univ := by
  intro x hx
  rw [HelmholtzOperator, laplacian_planeWave]
  rw [hunit]
  norm_num

theorem helmholtzEquation_planeWave2D (k : ℝ) (d : Point2)
    (hdir : UnitDirection2D d) :
    HelmholtzEquation2D k (planeWave k d) Set.univ := by
  rw [helmholtzEquation2D_iff]
  exact helmholtzEquation_planeWave k d hdir

structure ExternalDirichletProblem (n : ℕ) where
  k : ℝ
  direction : Point n
  configuration : Configuration n
  frequency_pos : 0 < k
  direction_unit : dot direction direction = 1

def ExternalDirichletProblem.incident
    {n : ℕ} (P : ExternalDirichletProblem n) : Point n → ℂ :=
  planeWave P.k P.direction

theorem externalDirichletProblem_incident_helmholtz
    {n : ℕ} (P : ExternalDirichletProblem n) :
    HelmholtzEquation P.k P.incident (exterior P.configuration) := by
  intro x hx
  exact helmholtzEquation_planeWave P.k P.direction P.direction_unit x
    (Set.mem_univ x)

structure ScatteringSolution {n : ℕ} (P : ExternalDirichletProblem n) where
  scattered : Point n → ℂ
  total : Point n → ℂ
  decomposition : ∀ x, total x = planeWave P.k P.direction x + scattered x
  total_smooth : ContDiffOn ℝ 2 total (exterior P.configuration)
  scattered_smooth : ContDiffOn ℝ 2 scattered (exterior P.configuration)
  total_helmholtz : HelmholtzEquation P.k total (exterior P.configuration)
  scattered_helmholtz : HelmholtzEquation P.k scattered (exterior P.configuration)
  sound_soft : SoundSoft P.configuration total
  outgoing : Sommerfeld n P.k scattered

def ExternalDirichletExistence {n : ℕ} (P : ExternalDirichletProblem n) : Prop :=
  Nonempty (ScatteringSolution P)

def RellichUnique {n : ℕ} (P : ExternalDirichletProblem n) : Prop :=
  ∀ U V : ScatteringSolution P, U.scattered = V.scattered

structure RellichUniquenessCondition
    {n : ℕ} (P : ExternalDirichletProblem n) where
  zero_kernel :
    ∀ u : Point n → ℂ,
      HelmholtzEquation P.k u (exterior P.configuration) →
      Sommerfeld n P.k u →
      SoundSoft P.configuration u →
      u = fun _ => 0

structure RellichDifferenceData
    {n : ℕ} (P : ExternalDirichletProblem n)
    (U V : ScatteringSolution P) where
  helmholtz_difference :
    HelmholtzEquation P.k
      (fun x => U.total x - V.total x)
      (exterior P.configuration)
  outgoing_difference :
    Sommerfeld n P.k (fun x => U.total x - V.total x)

def RellichDifferenceClosure
    {n : ℕ} (P : ExternalDirichletProblem n) : Prop :=
  ∀ U V : ScatteringSolution P, RellichDifferenceData P U V

theorem scattering_difference_is_sound_soft
    {n : ℕ} {P : ExternalDirichletProblem n}
    (U V : ScatteringSolution P) :
    SoundSoft P.configuration (fun x => U.total x - V.total x) := by
  intro b hb x hx
  have hU := U.sound_soft b hb x hx
  have hV := V.sound_soft b hb x hx
  change U.total x - V.total x = 0
  rw [hU, hV]
  simp

theorem rellich_unique_scattering
    {n : ℕ} {P : ExternalDirichletProblem n}
    (R : RellichUniquenessCondition P)
    {U V : ScatteringSolution P}
    (D : RellichDifferenceData P U V) :
    U.total = V.total ∧ U.scattered = V.scattered := by
  have hsoft := scattering_difference_is_sound_soft U V
  have hzero := R.zero_kernel
    (fun x => U.total x - V.total x)
    D.helmholtz_difference D.outgoing_difference hsoft
  have htotal : U.total = V.total := by
    funext x
    have hx := congrFun hzero x
    exact sub_eq_zero.mp hx
  have hscattered : U.scattered = V.scattered := by
    funext x
    calc
      U.scattered x = U.total x - planeWave P.k P.direction x := by
        rw [U.decomposition x]
        ring
      _ = V.total x - planeWave P.k P.direction x := by rw [htotal]
      _ = V.scattered x := by
        rw [V.decomposition x]
        ring
  exact ⟨htotal, hscattered⟩

theorem rellichUnique_of_zero_kernel_and_difference_closure
    {n : ℕ} {P : ExternalDirichletProblem n}
    (R : RellichUniquenessCondition P)
    (hClosure : RellichDifferenceClosure P) :
    RellichUnique P := by
  intro U V
  exact (rellich_unique_scattering R (hClosure U V)).2

theorem scattering_solution_total_eq_of_rellichUnique
    {n : ℕ} {P : ExternalDirichletProblem n}
    (hRellich : RellichUnique P) (U V : ScatteringSolution P) :
    U.total = V.total := by
  have hscattered : U.scattered = V.scattered := hRellich U V
  funext x
  rw [U.decomposition, V.decomposition, hscattered]

theorem scattering_solution_eq_of_rellichUnique
    {n : ℕ} {P : ExternalDirichletProblem n}
    (hRellich : RellichUnique P) (U V : ScatteringSolution P) :
    U = V := by
  have hscattered : U.scattered = V.scattered := hRellich U V
  have htotal : U.total = V.total :=
    scattering_solution_total_eq_of_rellichUnique hRellich U V
  cases U with
  | mk Uscattered Utotal Udecomposition Utotal_smooth Uscattered_smooth
      Utotal_helmholtz Uscattered_helmholtz Usound_soft Uoutgoing =>
    cases V with
    | mk Vscattered Vtotal Vdecomposition Vtotal_smooth Vscattered_smooth
        Vtotal_helmholtz Vscattered_helmholtz Vsound_soft Voutgoing =>
      simp_all

theorem exists_unique_scattering_solution_of_wellposed
    {n : ℕ} {P : ExternalDirichletProblem n}
    (hExist : ExternalDirichletExistence P)
    (hUnique : RellichUnique P) :
    ExternalDirichletExistence P ∧
      ∀ U V : ScatteringSolution P, U = V := by
  refine ⟨hExist, ?_⟩
  intro U V
  exact scattering_solution_eq_of_rellichUnique hUnique U V

theorem exists_unique_scattering_solution_of_rellich_certificate
    {n : ℕ} {P : ExternalDirichletProblem n}
    (hExist : ExternalDirichletExistence P)
    (R : RellichUniquenessCondition P)
    (hClosure : RellichDifferenceClosure P) :
    ExternalDirichletExistence P ∧
      ∀ U V : ScatteringSolution P, U = V := by
  exact exists_unique_scattering_solution_of_wellposed hExist
    (rellichUnique_of_zero_kernel_and_difference_closure R hClosure)

def ScatteringSolution.toPhysicalField
    {n : ℕ} {P : ExternalDirichletProblem n}
    (S : ScatteringSolution P) : PhysicalField n where
  k := P.k
  direction := P.direction
  scattered := S.scattered
  total := S.total
  decomposition := S.decomposition
  sound_soft := SoundSoft P.configuration S.total
  outgoing := S.outgoing

structure ExteriorSynthesisWitness {n m : ℕ}
    (P : ExternalDirichletProblem n) (K : Set (Point n))
    (v : JetField n m) (ε b₀ : ℝ) where
  solution : ScatteringSolution P
  realized_jets : JetField n m
  clearance : P.configuration.clearance K b₀
  value_eq : realized_jets.value = solution.total
  approximation : CmError K realized_jets v ε

def ExteriorSynthesisWitness.toSynthesisWitness
    {n m : ℕ} {P : ExternalDirichletProblem n} {K : Set (Point n)}
    {v : JetField n m} {ε b₀ : ℝ}
    (W : ExteriorSynthesisWitness P K v ε b₀) :
    SynthesisWitness n m P.k P.direction K v ε b₀ := by
  refine {
    configuration := P.configuration
    clearance := W.clearance
    physical := {
      field := W.solution.toPhysicalField
      jets := W.realized_jets
      value_eq := W.value_eq
    }
    fixed_incident := ⟨rfl, rfl⟩
    sound_soft := ?_
    approximation := W.approximation
  }
  rfl

structure HelmholtzTarget2D (m : ℕ) (k : ℝ) where
  carrier : Set Point2
  neighborhood : Set Point2
  field : Point2 → ℂ
  jets : JetField 2 m
  carrier_subset_neighborhood : carrier ⊆ neighborhood
  neighborhood_open : IsOpen neighborhood
  field_smooth : ContDiffOn ℝ 2 field neighborhood
  complement_connected : IsConnected carrierᶜ
  helmholtz : HelmholtzEquation2D k field neighborhood
  value_compatibility : jets.value = field
  jet_compatibility : JetField.derivativeCompatible field jets

def HelmholtzTarget2D.nonempty {m : ℕ} {k : ℝ}
    (T : HelmholtzTarget2D m k) : Prop :=
  T.carrier.Nonempty

structure HelmholtzRunge2D (m : ℕ) where
  operator : HerglotzOperator 2 m
  approximation :
    ∀ (k : ℝ) (T : HelmholtzTarget2D m k) (η : ℝ), 0 < η →
      ∃ a : Point2 → ℂ,
        CmError T.carrier (operator.output a) T.jets η

structure PassiveSphereRealizer2D
    (m : ℕ) (R : HelmholtzRunge2D m) where
  realize :
    ∀ (k : ℝ) (d : Point2) (T : HelmholtzTarget2D m k)
      (a : Point2 → ℂ) (η b₀ : ℝ), 0 < η → 0 < b₀ →
      Nonempty
        (SynthesisWitness 2 m k d T.carrier
          (R.operator.output a) η b₀)

structure PassiveExteriorRealizer2D
    (m : ℕ) (R : HelmholtzRunge2D m) where
  realize :
    ∀ (k : ℝ) (d : Point2) (T : HelmholtzTarget2D m k)
      (a : Point2 → ℂ) (η b₀ : ℝ), 0 < k → 0 < η → 0 < b₀ →
      ∃ P : ExternalDirichletProblem 2,
        P.k = k ∧ P.direction = d ∧
          Nonempty
            (ExteriorSynthesisWitness P T.carrier
              (R.operator.output a) η b₀)

theorem helmholtz_target_has_connected_complement
    {m : ℕ} {k : ℝ} (T : HelmholtzTarget2D m k) :
    IsConnected T.carrierᶜ :=
  T.complement_connected

theorem helmholtz_target_value_is_helmholtz
    {m : ℕ} {k : ℝ} (T : HelmholtzTarget2D m k) :
    HelmholtzEquation2D k T.field T.neighborhood :=
  T.helmholtz

theorem helmholtz_target_field_is_smooth
    {m : ℕ} {k : ℝ} (T : HelmholtzTarget2D m k) :
    ContDiffOn ℝ 2 T.field T.neighborhood :=
  T.field_smooth

theorem helmholtz_target_jets_have_correct_value
    {m : ℕ} {k : ℝ} (T : HelmholtzTarget2D m k) :
    T.jets.value = T.field :=
  T.value_compatibility

theorem helmholtz_target_jets_are_derivatives
    {m : ℕ} {k : ℝ} (T : HelmholtzTarget2D m k) :
    JetField.derivativeCompatible T.field T.jets :=
  T.jet_compatibility

theorem helmholtz_runge_gives_finite_jet
    {m : ℕ} (R : HelmholtzRunge2D m)
    {k : ℝ} {T : HelmholtzTarget2D m k}
    {S : FiniteJetSample 2 m} {η : ℝ}
    (hη : 0 < η) (hS : ∀ (q : JetIndex 2 m × Point2),
      List.Mem q S → q.2 ∈ T.carrier) :
    ∃ a : Point2 → ℂ,
      FiniteJetError S (R.operator.output a) T.jets η := by
  obtain ⟨a, ha⟩ := R.approximation k T η hη
  exact ⟨a, cm_error_restricts_to_finite_jet ha hS⟩

theorem helmholtz_runge_and_sphere_realizer
    {m : ℕ} (R : HelmholtzRunge2D m)
    (P : PassiveSphereRealizer2D m R)
    {k : ℝ} {T : HelmholtzTarget2D m k}
    (d : Point2) (ε b₀ : ℝ) (hε : 0 < ε) (hb₀ : 0 < b₀) :
    Nonempty (SynthesisWitness 2 m k d T.carrier T.jets ε b₀) := by
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨a, ha⟩ := R.approximation k T (ε / 2) hhalf
  obtain ⟨w⟩ := P.realize k d T a (ε / 2) b₀ hhalf hb₀
  refine ⟨{ configuration := w.configuration
            clearance := w.clearance
            physical := w.physical
            fixed_incident := w.fixed_incident
            sound_soft := w.sound_soft
            approximation := ?_ }⟩
  simpa [add_halves] using cm_error_triangle w.approximation ha

theorem helmholtz_runge_and_exterior_realizer
    {m : ℕ} (R : HelmholtzRunge2D m)
    (P : PassiveExteriorRealizer2D m R)
    {k : ℝ} {T : HelmholtzTarget2D m k}
    (d : Point2) (ε b₀ : ℝ) (hk : 0 < k) (hε : 0 < ε) (hb₀ : 0 < b₀) :
    ∃ Q : ExternalDirichletProblem 2,
      Q.k = k ∧ Q.direction = d ∧
        Nonempty (ExteriorSynthesisWitness Q T.carrier T.jets ε b₀) := by
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨a, ha⟩ := R.approximation k T (ε / 2) hhalf
  obtain ⟨Q, hQk, hQd, ⟨w⟩⟩ :=
    P.realize k d T a (ε / 2) b₀ hk hhalf hb₀
  refine ⟨Q, hQk, hQd, ⟨{
    solution := w.solution
    realized_jets := w.realized_jets
    clearance := w.clearance
    value_eq := w.value_eq
    approximation := ?_
  }⟩⟩
  simpa [add_halves] using cm_error_triangle w.approximation ha

theorem helmholtz_runge_and_exterior_realizer_to_synthesis
    {m : ℕ} (R : HelmholtzRunge2D m)
    (P : PassiveExteriorRealizer2D m R)
    {k : ℝ} {T : HelmholtzTarget2D m k}
    (d : Point2) (ε b₀ : ℝ) (hk : 0 < k) (hε : 0 < ε) (hb₀ : 0 < b₀) :
    ∃ Q : ExternalDirichletProblem 2,
      Q.k = k ∧ Q.direction = d ∧
        Nonempty (SynthesisWitness 2 m Q.k Q.direction
          T.carrier T.jets ε b₀) := by
  obtain ⟨Q, hQk, hQd, ⟨w⟩⟩ :=
    helmholtz_runge_and_exterior_realizer R P d ε b₀ hk hε hb₀
  refine ⟨Q, hQk, hQd, ⟨w.toSynthesisWitness⟩⟩

def constantField2D (c : ℂ) : Point2 → ℂ :=
  fun _ => c

theorem constantField2D_laplacian_zero
    {c : ℂ} :
    laplacian2D (constantField2D c) = fun _ => 0 := by
  have h0 : directionalDerivative 0 (constantField2D c) = fun _ => 0 := by
    funext x
    have hderiv : fderiv ℝ (fun _ : Point2 => c) x = 0 :=
      fderiv_const_apply (𝕜 := ℝ) c
    change (fderiv ℝ (fun _ : Point2 => c) x) (Pi.single 0 1) = 0
    rw [hderiv]
    simp
  have h1 : directionalDerivative 1 (constantField2D c) = fun _ => 0 := by
    funext x
    have hderiv : fderiv ℝ (fun _ : Point2 => c) x = 0 :=
      fderiv_const_apply (𝕜 := ℝ) c
    change (fderiv ℝ (fun _ : Point2 => c) x) (Pi.single 1 1) = 0
    rw [hderiv]
    simp
  have hzero (i : Fin 2) :
      directionalDerivative i (fun _ : Point2 => (0 : ℂ)) = fun _ => 0 := by
    funext x
    have hderiv : fderiv ℝ (fun _ : Point2 => (0 : ℂ)) x = 0 :=
      fderiv_const_apply (𝕜 := ℝ) (0 : ℂ)
    change (fderiv ℝ (fun _ : Point2 => (0 : ℂ)) x) (Pi.single i 1) = 0
    rw [hderiv]
    simp
  have hsecond0 :
      secondDirectionalDerivative 0 (constantField2D c) = fun _ => 0 := by
    unfold secondDirectionalDerivative
    rw [h0, hzero]
  have hsecond1 :
      secondDirectionalDerivative 1 (constantField2D c) = fun _ => 0 := by
    unfold secondDirectionalDerivative
    rw [h1, hzero]
  funext x
  simp only [laplacian2D, congrFun hsecond0 x, congrFun hsecond1 x,
    zero_add]

theorem nonzero_constant_not_helmholtz2D
    {k : ℝ} (hk : 0 < k) {c : ℂ} (hc : c ≠ 0)
    {Ω : Set Point2} (hΩ : Ω.Nonempty) :
    ¬ HelmholtzEquation2D k (constantField2D c) Ω := by
  intro h
  obtain ⟨x, hx⟩ := hΩ
  have heq := h x hx
  rw [constantField2D_laplacian_zero] at heq
  simp only [zero_add] at heq
  have hk0 : (k : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hk)
  have hksq : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hk0
  exact hc (by
    apply (mul_eq_zero.mp heq).resolve_left hksq)

end Passive
