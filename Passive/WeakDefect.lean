import Passive.WeakDriver

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

namespace WeakLayer

variable (R : Radial n k) (S : SphereData n) (A : Rig n)
variable {M τ : ℝ}

def row (i : A.J) (u : Sph n) (j : A.J) : ℝ := by
  classical
  exact if i = j then 0 else major R (A.b j) (rim (A.b i) u.val)

def Diagonal (τ : ℝ) (b : Ball n) : Prop :=
  ∀ φ ψ : Density n, ‖(imprint R S b φ - φ) - (imprint R S b ψ - ψ)‖ ≤ τ * ‖φ-ψ‖

def RowFar (M : ℝ) : Prop :=
  ∀ i j : A.J, i ≠ j → ∀ u : Sph n,
    M ≤ euclidean (rim (A.b i) u.val - (A.b j).center)

theorem neighbor_bound (hn : 2 ≤ n) (hc : ∀ i, Control R S M (A.b i))
    (ht : ∀ i, (A.b i).radius < 1) (hfar : RowFar A M)
    (v w : A.Input) (i j : A.J) (u : Sph n) :
    ‖neighbor R S A v i j u - neighbor R S A w i j u‖ ≤ row R A i u j * ‖v-w‖ := by
  by_cases h : i = j
  · subst j
    simp [row,neighbor_self]
  · rw [neighbor_other R S A v h, neighbor_other R S A w h]
    simp only [row, if_neg h]
    exact at_index R S A hn hc ht _ j (hfar i j h u) v w

theorem neighbor_sum (hn : 2 ≤ n) (hc : ∀ i, Control R S M (A.b i))
    (ht : ∀ i, (A.b i).radius < 1) (hfar : RowFar A M)
    (v w : A.Input) (i : A.J) (u : Sph n) :
    ‖(∑ j, neighbor R S A v i j u) - ∑ j, neighbor R S A w i j u‖ ≤
      (∑ j, row R A i u j) * ‖v-w‖ := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum
    fun j _ => neighbor_bound R S A hn hc ht hfar v w i j u)

theorem edge_defect (hn : 2 ≤ n) (hc : ∀ i, Control R S M (A.b i))
    (ht : ∀ i, (A.b i).radius < 1) (hτ : 0 < τ)
    (hdiag : ∀ i, Diagonal R S (τ/2) (A.b i)) (hfar : RowFar A M)
    (hrow : ∀ i u, (∑ j, row R A i u j) ≤ τ/2) (v w : A.Input) :
    ‖(v - edge R S A v) - (w - edge R S A w)‖ ≤ τ * ‖v-w‖ := by
  apply A.inputBound (mul_nonneg hτ.le (norm_nonneg _))
  intro i u
  let D := (imprint R S (A.b i) (v i) - v i) - (imprint R S (A.b i) (w i) - w i)
  have hd : ‖D u‖ ≤ τ/2 * ‖v-w‖ :=
    (D.norm_coe_le_norm u).trans ((hdiag i _ _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (v-w) i) (half_pos hτ).le))
  let N := (∑ j, neighbor R S A v i j u) - ∑ j, neighbor R S A w i j u
  have hN : ‖N‖ ≤ τ/2 * ‖v-w‖ :=
    (neighbor_sum R S A hn hc ht hfar v w i u).trans
      (mul_le_mul_of_nonneg_right (hrow i u) (norm_nonneg _))
  have he : ((v - edge R S A v) - (w - edge R S A w)) i u = -D u - N := by
    simp only [edge, D, N, Pi.sub_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.sum_apply]
    abel
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  linarith

end WeakLayer
end Layer
end Physical
end Passive
end
