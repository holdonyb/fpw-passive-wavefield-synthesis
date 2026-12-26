import Passive.DualKernel

/-! Continuous kernels and uniform limits of symmetric kernels. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

/-- Approximate the rows of K by a finite partition of unity. -/
lemma separate (K : Kernel n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (Sph n)) (b : Sph n → Density n),
      ∀ x y, ‖K (x,y) - ∑ z ∈ s, b z x * K (z,y)‖ ≤ ε := by
  classical
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous K.curry.continuous) ε hε
  obtain ⟨s,hs⟩ := (isCompact_univ : IsCompact (univ : Set (Sph n))).elim_finite_subcover
    (fun z => ball z δ) (fun _ => isOpen_ball)
    (fun z _ => mem_iUnion.mpr ⟨z,mem_ball_self hδ⟩)
  let a := fun z x : Sph n => max (δ - dist x z) 0
  let A := fun x => ∑ z ∈ s, a z x
  have hc (z : Sph n) : Continuous (a z) := by unfold a; fun_prop
  have hA : Continuous A := continuous_finsetSum s fun z _ => hc z
  have hp (x : Sph n) : 0 < A x := by
    obtain ⟨z,hz,hn⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact Finset.sum_pos' (fun z _ => le_max_right _ _)
      ⟨z,hz,lt_max_of_lt_left (sub_pos.mpr (mem_ball.mp hn))⟩
  let b (z : Sph n) : Density n := ⟨fun x => ((a z x / A x : ℝ) : ℂ),
    Complex.continuous_ofReal.comp ((hc z).div hA (fun x => (hp x).ne'))⟩
  refine ⟨s,b,fun x y => ?_⟩
  have hb : (∑ z ∈ s, a z x / A x) = 1 := by rw [← Finset.sum_div]; exact div_self (hp x).ne'
  have hbc : (∑ z ∈ s, b z x) = 1 := by
    change ∑ z ∈ s, ((a z x / A x : ℝ) : ℂ) = 1
    rw [← Complex.ofReal_sum,hb,Complex.ofReal_one]
  have he : K (x,y) - ∑ z ∈ s, b z x * K (z,y) =
      ∑ z ∈ s, b z x * (K (x,y) - K (z,y)) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hbc,one_mul]
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun z => a z x / A x * ε)
    (fun z _ => ?_)).trans_eq (by rw [← Finset.sum_mul,hb,one_mul]))
  have hd' := div_nonneg (le_max_right (δ - dist x z) 0) (hp x).le
  rw [norm_mul,show ‖b z x‖ = a z x / A x by
    exact (Complex.norm_real _).trans (Real.norm_of_nonneg hd')]
  by_cases ht : dist x z < δ
  · have hxy : dist (K (x,y)) (K (z,y)) ≤ ε :=
      (ContinuousMap.dist_apply_le_dist y).trans (hd ht).le
    exact mul_le_mul_of_nonneg_left (by rwa [dist_eq_norm] at hxy) hd'
  · simp [a,max_eq_right (sub_nonpos.mpr (not_lt.mp ht))]

variable (S : SphereData n)

lemma separable_rank (K : Kernel n) (s : Finset (Sph n)) (b : Sph n → Density n)
    (P : Kernel n) (hp : ∀ x y, P (x,y) = ∑ z ∈ s, b z x * K (z,y))
    (L : Density n →ₗ[ℂ] ℂ) : ∃ g, ∀ f, L (applyK S P f) = dual S f g := by
  have he (f : Density n) : applyK S P f =
      ∑ z ∈ s, dual S f (K.curry z) • b z := by
    ext x
    rw [applyK_eval,ContinuousMap.sum_apply]
    simp only [hp,Finset.mul_sum,ContinuousMap.smul_apply,smul_eq_mul,dual,← integral_mul_const]
    rw [integral_finsetSum s (fun z _ => cInt S (by fun_prop))]
    apply Finset.sum_congr rfl
    intro z _
    apply integral_congr_ae
    filter_upwards with y
    rw [ContinuousMap.curry_apply]
    ring
  refine ⟨∑ z ∈ s, L (b z) • K.curry z,fun f => ?_⟩
  rw [he,map_sum]
  simp only [map_smul,dual,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul,Finset.mul_sum,← integral_mul_const]
  rw [integral_finsetSum s (fun z _ => cInt S (by fun_prop))]
  apply Finset.sum_congr rfl
  intro z _
  apply integral_congr_ae
  filter_upwards with y
  ring

theorem applyK_paired (K : Kernel n) : Paired (dual S) (applyK S K) := by
  intro ε hε
  obtain ⟨s,b,hb⟩ := separate K hε
  let P : Kernel n := ⟨fun p => ∑ z ∈ s, b z p.1 * K (z,p.2),by fun_prop⟩
  refine ⟨applyK S (K-P),applyK S (flip (K-P)),applyK_bound S _ hb,
    applyK_bound S _ (fun x y => hb y x),applyK_dual S _, ?_⟩
  intro L
  obtain ⟨g,hg⟩ := separable_rank S K s b P (fun _ _ => rfl) L
  refine ⟨g,fun f => ?_⟩
  rw [applyK_diff,sub_sub_cancel,hg]

lemma symmetric_paired (T : Density n → Density n) (ht : T 0 = 0)
    (h : ∀ δ : ℝ, 0 < δ → ∃ K : Kernel n,
      (∀ x y, K (x,y) = K (y,x)) ∧
      ∀ f g, ‖(T f - applyK S K f) - (T g - applyK S K g)‖ ≤ δ * ‖f-g‖) :
    Paired (dual S) T := by
  have sym (x y : Density n) : dual S (T x) y = dual S x (T y) := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    have hp : Tendsto (fun t : ℝ => t * ‖x‖ * ‖y‖ + ‖x‖ * (t * ‖y‖))
        (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have hh : Continuous (fun t : ℝ => t * ‖x‖ * ‖y‖ + ‖x‖ * (t * ‖y‖)) := by fun_prop
      simpa using hh.tendsto 0
    apply ge_of_tendsto hp
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨K,hk,hv⟩ := h δ hδ
    have hn (u : Density n) : ‖T u - applyK S K u‖ ≤ δ * ‖u‖ := by
      simpa only [ht,show applyK S K 0 = 0 by simp [applyK],sub_zero] using hv u 0
    have hflip : flip K = K := by ext ⟨a,b⟩; exact hk b a
    have haux : dual S (T x) y - dual S x (T y) =
        dual S (T x - applyK S K x) y - dual S x (T y - applyK S K y) := by
      rw [dual_sub,dual_sub_right,applyK_dual,hflip]
      abel
    rw [haux]
    exact (norm_sub_le _ _).trans (add_le_add
      ((dual_bound _ _ _).trans (mul_le_mul_of_nonneg_right (hn x) (norm_nonneg _)))
      ((dual_bound _ _ _).trans (mul_le_mul_of_nonneg_left (hn y) (norm_nonneg _))))
  intro ε hε
  obtain ⟨K,hk,hv⟩ := h _ (half_pos hε)
  obtain ⟨V,W,hV,hW,hvw,hreg⟩ := applyK_paired S K _ (half_pos hε)
  let A := fun f => T f - applyK S K f
  have bound {U : Density n → Density n}
      (hu : ∀ x y, ‖U x - U y‖ ≤ ε/2 * ‖x-y‖) (x y : Density n) :
      ‖A x + U x - (A y + U y)‖ ≤ ε * ‖x-y‖ := by
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add (hv x y) (hu x y)).trans_eq (by ring))
  refine ⟨fun x => A x + V x,fun x => A x + W x,bound hV,bound hW,?_,?_⟩
  · have hflip : flip K = K := by ext ⟨a,b⟩; exact hk b a
    intro x y
    unfold A
    rw [dual_add,dual_add_right,hvw,dual_sub,dual_sub_right,applyK_dual,hflip,sym]
  · intro L
    obtain ⟨g,hg⟩ := hreg L
    refine ⟨g,fun f => ?_⟩
    unfold A
    rw [← sub_sub,sub_sub_cancel,hg]
end Boundary
end Passive
end
