import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.FDeriv.Basic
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

end Passive
