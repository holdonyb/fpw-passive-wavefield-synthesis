import Passive.SoloControl

/-! A driver made of independently solved balls, with cross interactions as its only trace defect. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Size
open Physical Physical.Layer
open Cavity Conservation Conservation.Outer Boundary Sharp Closure Equal
variable {n : ℕ} {k : ℝ}
variable {hn : 2 ≤ n} {hk : 0 < k} {a M C τ : ℝ} {A : Rig n}

lemma control_entry (hc : Control hn hk a M C) (hC : 0 < C) (ha : Common A a)
    (x : Point n) (i : A.J) (hx : M ≤ euclidean (x-(A.b i).center)) (v w : A.Input) :
    ‖(solo hn hk (A.b i) (v i)).f x - (solo hn hk (A.b i) (w i)).f x‖ ≤
      bound C x (A.b i).center * ‖v-w‖ := by
  exact (hc _ (ha i) x hx _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (v-w) i)
    (div_nonneg hC.le (Real.rpow_nonneg (enn _) _)))

lemma field_bound (hc : Control hn hk a M C) (hC : 0 < C) (ha : Common A a)
    (x : Point n) (hx : ∀ i, M ≤ euclidean (x-(A.b i).center)) (v w : A.Input) :
    ‖field hn hk A v x - field hn hk A w x‖ ≤
      (∑ i, bound C x (A.b i).center) * ‖v-w‖ := by
  unfold field
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => control_entry hc hC ha x i (hx i) v w)

lemma field_tail (hc : Control hn hk a M C) (hC : 0 < C) (ha : Common A a)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ x, B ≤ euclidean x → ∀ v w, ‖field hn hk A v x - field hn hk A w x‖ ≤
      δ * ‖v-w‖ := by
  have hfar : ∀ᶠ x in infinityE n, ∀ i, M ≤ euclidean (x-(A.b i).center) :=
    eventually_all.mpr fun i => (WeakLayer.far_dist _).eventually (eventually_ge_atTop M)
  have hlim : Tendsto (fun x => ∑ i, bound C x (A.b i).center) (infinityE n) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (f := fun i x => bound C x (A.b i).center) (a := fun _ => 0)
        Finset.univ (fun i _ => tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop (spreadPos hn)).comp (WeakLayer.far_dist _)))
  apply farCriterion.mp
  filter_upwards [hfar,hlim.eventually_lt_const hδ] with x hx h v w
  exact (field_bound hc hC ha x hx v w).trans (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))

def independent (hc : Control hn hk a M C) (hC : 0 < C) (ha : Common A a) : Driver A k where
  lift := trial hn hk A
  zero := fun x hx => Finset.sum_eq_zero fun i _ =>
    response_zero (singleBall (A.b i)) hn hk x (fun _ => hx i)
  zeroEdge := margin_zero _ _ _
  tail := field_tail hc hC ha

def cross (A : Rig n) (C : ℝ) (i : A.J) (u : Sph n) (j : A.J) : ℝ := by
  classical
  exact if i = j then 0 else bound C (rim (A.b i) u.val) (A.b j).center

lemma interaction_bound (hc : Control hn hk a M C) (hC : 0 < C) (ha : Common A a)
    (hfar : WeakLayer.RowFar A M) (v w : A.Input) (i j : A.J) (u : Sph n) :
    ‖interaction hn hk A v i j u - interaction hn hk A w i j u‖ ≤ cross A C i u j * ‖v-w‖ := by
  classical
  by_cases hij : i = j
  · subst j
    simp [interaction_zero,cross]
  · rw [interaction_other _ _ _ _ hij,interaction_other _ _ _ _ hij]
    simpa only [cross,if_neg hij] using control_entry hc hC ha _ j (hfar i j hij u) v w

theorem independent_defect (hc : Control hn hk a M C) (hC : 0 < C) (ha : Common A a)
    (hτ : 0 < τ) (hfar : WeakLayer.RowFar A M)
    (hrow : ∀ i u, (∑ j, cross A C i u j) ≤ τ) :
    (independent hc hC ha).Defect τ := by
  intro v w
  apply A.inputBound (mul_nonneg hτ.le (norm_nonneg _))
  intro i u
  let g (v : A.Input) (j) := interaction hn hk A v i j u
  have he : ((independent hc hC ha).residual v - (independent hc hC ha).residual w) i u =
      -((∑ j, g v j) - ∑ j, g w j) := by
    change ((v-margin hn hk A v)-(w-margin hn hk A w)) i u = _
    simp only [Pi.sub_apply,margin,ContinuousMap.sub_apply,ContinuousMap.add_apply,
      ContinuousMap.sum_apply,g]
    abel
  rw [he,norm_neg,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (hrow i u) (norm_nonneg _))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => interaction_bound hc hC ha hfar v w i j u
end Size
end Passive
end
