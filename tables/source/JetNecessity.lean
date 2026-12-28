import Passive.PhysicalGap

/-! Commuting derivatives and traced pairs for the ordered jets of a classical solution. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Moment
open Physical Physical.Layer
open Cavity Conservation Conservation.Outer Boundary Sharp Closure
variable {n : ℕ} {k : ℝ}

variable {u : Point n → ℂ} {x : Point n} {j : ℕ} {a : List (Fin n) → ℂ}

lemma regular_word (h : ∀ᶠ y in 𝓝 x, Regular k u y) (l : List (Fin n)) :
    ∀ᶠ y in 𝓝 x, Regular k (iteratedDirectionalDerivative l u) y := by
  induction l with
  | nil => exact h
  | cons i l ih => exact ih.eventually_nhds.mono fun _ hy => Regular.d hy (Runge.unitAxis i)

lemma permuted_word (h : ∀ᶠ y in 𝓝 x, Regular k u y)
    {l l' : List (Fin n)} (hp : l.Perm l') :
    iteratedDirectionalDerivative l u =ᶠ[𝓝 x] iteratedDirectionalDerivative l' u := by
  induction hp with
  | nil => exact Filter.EventuallyEq.refl _ _
  | cons i _ ih => exact Runge.derivative_congr ih i
  | swap i t l =>
    filter_upwards [regular_word h l] with y hy
    exact dcomm hy.smooth (Runge.unitAxis t) (Runge.unitAxis i)
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

lemma contraction (h : ∀ᶠ y in 𝓝 x, Regular k u y) (l : List (Fin n)) :
    (∑ i : Fin n, iteratedDirectionalDerivative (i::i::l) u x) =
      -((k:ℂ)^2) * iteratedDirectionalDerivative l u x := by
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left (regular_word h l).self_of_nhds.pde

theorem local_conditions (h : ∀ᶠ y in 𝓝 x, Regular k u y)
    (he : ∀ l : List (Fin n), l.length ≤ j → iteratedDirectionalDerivative l u x = a l) :
    (∀ l l' : List (Fin n), l.length ≤ j → l.Perm l' → a l = a l') ∧
    ∀ l : List (Fin n), l.length + 2 ≤ j →
      (∑ i : Fin n, a (i::i::l)) = -((k:ℂ)^2) * a l := by
  constructor
  · intro l l' hl hp
    rw [← he l hl,← he l' (hp.length_eq ▸ hl)]
    exact (permuted_word h hp).eq_of_nhds
  intro l hl
  rw [← he l (by omega),← contraction h l]
  exact Finset.sum_congr rfl fun i _ => (he _ (by simpa only [List.length_cons,Nat.add_assoc] using hl)).symm


theorem classical_conditions {U : Set (Point n)}
    (hn : 2 ≤ n) (hk : 0 < k) (ho : IsOpen U) (hx : x ∈ U)
    (hu : ContDiffOn ℝ 2 u U) (heq : HelmholtzEquation k u U)
    (he : ∀ l : List (Fin n), l.length ≤ j → iteratedDirectionalDerivative l u x = a l) :
    (∀ l l' : List (Fin n), l.length ≤ j → l.Perm l' → a l = a l') ∧
    ∀ l : List (Fin n), l.length + 2 ≤ j →
      (∑ i : Fin n, a (i::i::l)) = -((k:ℂ)^2) * a l := by
  refine local_conditions (k := k) ?_ he
  filter_upwards [ho.eventually_mem hx] with y hy
  exact classical_regular hn (RadialKernel.build hn hk) ho hu heq hy
end Moment
end Passive
end
