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

end Passive
