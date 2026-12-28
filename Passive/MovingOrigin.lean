import Passive.FixedDriver

/-! Decay of first derivatives and translation of the uniform Sommerfeld condition. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Move
open Physical Physical.Layer
open Cavity
variable {n : ℕ} {k : ℝ}

variable {u : Point n → ℂ} {x : Point n}

lemma dir_shift (z : Point n) (i : Fin n) (f : Point n → ℂ) :
    directionalDerivative i (fun t => f (t-z)) = fun t => directionalDerivative i f (t-z) := by
  funext t
  exact congrArg (fun L : Point n →L[ℝ] ℂ => L (Pi.single i 1)) (fderiv_comp_sub z)

lemma reg_shift (z : Point n) (h : Regular k u (x-z)) :
    Regular k (fun t => u (t-z)) x := by
  refine ⟨h.smooth.comp x (f := fun t => t-z) (by fun_prop),?_⟩
  simpa only [HelmholtzOperator,laplacian,secondDirectionalDerivative,
    dir_shift] using h.pde

lemma weighted_near (hn : 2 ≤ n) (hu : Fast u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in infinityE n, ∀ t, euclidean t < 1 →
      wt x * ‖u (t - -x)‖ ≤ C := by
  obtain ⟨M,hM⟩ := hu
  obtain ⟨B,hB⟩ := farCriterion.mp hM
  refine ⟨2^spread n * (|M|+1),by positivity,?_⟩
  filter_upwards [goFar.eventually (eventually_gt_atTop (B+1)),
    goFar.eventually (eventually_gt_atTop 2)] with x hb hx t ht
  have h : euclidean x - euclidean t ≤ euclidean (t - -x) := by
    rw [sub_neg_eq_add,add_comm,← sub_neg_eq_add]
    simpa only [eneg] using elower x (-t)
  have he : wt x ≤ 2^spread n * wt (t - -x) := by
    unfold wt
    rw [← Real.mul_rpow (by norm_num) (enn _)]
    exact Real.rpow_le_rpow (enn _) (by linarith) (spreadPos hn).le
  apply (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hB _ (by linarith)).trans
    (le_trans (le_abs_self _) (by linarith))) (by positivity)

lemma weighted_grad (hn : 2 ≤ n) (hk : 0 < k) (hu : Fast u) (hr : Radiates k u)
    (i : Fin n) : Fast (directionalDerivative i u) := by
  let U := {y : Point n | euclidean y < 1}
  have ho : IsOpen U := isOpen_lt econt continuous_const
  have h0 : (0:Point n) ∈ U := by change euclidean (0:Point n) < 1; rw [ezero]; norm_num
  obtain ⟨δ,hδ,hd⟩ := Conservation.interior_control hn hk 1 isCompact_singleton ho
    (singleton_subset_iff.mpr h0) zero_lt_one
  obtain ⟨C,hC,h⟩ := weighted_near hn hu
  obtain ⟨B,hB⟩ := farCriterion.mp hr.smooth
  let a := (δ/2)/C
  have ha : 0 < a := by unfold a; positivity
  refine ⟨1/a,?_⟩
  filter_upwards [h,goFar.eventually (eventually_gt_atTop (B+1))] with x hx hb
  let f := fun t => u (t - -x)
  have hf (t : Point n) (ht : t ∈ U) : Regular k f t := by
    apply reg_shift
    apply hB
    change euclidean t < 1 at ht
    rw [sub_neg_eq_add,add_comm,← sub_neg_eq_add]
    have hl := elower x (-t)
    rw [eneg] at hl
    linarith
  let z : ℂ := ↑(a * wt x)
  have hz : ‖z‖ = a * wt x := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ha.le (wt_nonneg _))]
  have hs (t : Point n) (ht : t ∈ U) := (hf t ht).mul z
  have hc (m : ℕ) : ContDiffOn ℝ m (fun t => z * f t) U :=
    fun t ht => ((hs t ht).smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  have hv := hd (fun t => z * f t) (fun _ => 0) (by simpa using hc 2) (hc 1)
    (fun _ ht => (hs _ ht).pde) contDiffOn_const contDiffOn_const (fun _ _ => zeroReg.pde)
  have he (t : Point n) (ht : t ∈ U) : ‖z * f t - 0‖ < δ := by
    rw [sub_zero,norm_mul,hz,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hx t ht) ha.le).trans_lt
      (by unfold a; rw [div_mul_cancel₀ _ hC.ne']; exact half_lt_self hδ)
  have hj := (hv he).2 ⟨[i],le_rfl⟩ 0 (mem_singleton _)
  change ‖D (Pi.single i 1) (fun t => z * f t) 0 -
    D (Pi.single i 1) (fun _ => 0) 0‖ < 1 at hj
  rw [dmul _ (dif (hf 0 h0).smooth)] at hj
  simp [D,f,hz,fderiv_comp_add_right] at hj
  rw [le_div_iff₀ ha,mul_comm,← mul_assoc]
  exact hj.le

lemma goes_sub (z : Point n) : Tendsto (fun x => x-z) (infinityE n) (infinityE n) :=
  tendsto_comap_iff.mpr (farSub (x := id) (z := fun _ => z) goFar
    (Eventually.of_forall fun _ => le_rfl))

lemma ratio_sub (z : Point n) :
    Tendsto (fun x => euclidean x / euclidean (x-z)) (infinityE n) (𝓝 1) :=
  farRatio (x := id) (z := fun _ => z) goFar (Eventually.of_forall fun _ => le_rfl)

lemma ray_diff (z : Point n) (i : Fin n) :
    Tendsto (fun x => (ray x - ray (x-z)) i) (infinityE n) (𝓝 0) := by
  have h₀ := (ratio_sub z).const_sub (1:ℝ)
  rw [sub_self] at h₀
  have h₁ := (tendsto_inv_atTop_zero.comp (goFar.comp (goes_sub z))).mul_const (z i)
  rw [zero_mul] at h₁
  have hr : ∀ᶠ x in infinityE n, ‖ray x i‖ ≤ 1 := by
    filter_upwards [goFar.eventually (eventually_gt_atTop 0)] with x hx
    exact (norm_le_pi_norm _ i).trans ((norm_le_e _).trans_eq (rayLen hx))
  have h₂ : Tendsto (fun x => (1 - euclidean x / euclidean (x-z)) * ray x i)
      (infinityE n) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at h₀ ⊢
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₀
    filter_upwards [hr] with x hx
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hx
  have h₃ := h₂.add h₁
  rw [add_zero] at h₃
  apply h₃.congr'
  filter_upwards [goFar.eventually (eventually_gt_atTop 0)] with x hx
  simp only [Function.comp_apply,Pi.sub_apply,ray,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

lemma expand (v : Point n) : D v u x =
    ∑ i, directionalDerivative i u x * (v i : ℂ) := by
  have he : v = ∑ i, v i • (Pi.single i 1 : Point n) := by
    ext i
    simp only [Finset.sum_apply,← Pi.single_smul,smul_eq_mul,mul_one]
    exact (Fintype.sum_pi_single i v).symm
  unfold D
  conv_lhs => rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,Complex.real_smul,mul_comm]
  rfl

lemma direction_error (hn : 2 ≤ n) (hk : 0 < k) (hu : Fast u) (hr : Radiates k u)
    (z : Point n) :
    Tendsto (fun x => outgoingScale n k (euclidean (x-z)) *
      D (ray x - ray (x-z)) u (x-z)) (infinityE n) (𝓝 0) := by
  simp_rw [expand,Finset.mul_sum,← mul_assoc]
  have ht (i : Fin n) (_ : i ∈ Finset.univ) :
      Tendsto (fun x => outgoingScale n k (euclidean (x-z)) *
        directionalDerivative i u (x-z) * ((ray x - ray (x-z)) i : ℂ)) (infinityE n) (𝓝 0) := by
    obtain ⟨C,hc⟩ := weighted_grad hn hk hu hr i
    apply vanMul (B := C)
    · filter_upwards [(goes_sub z).eventually hc] with x hx
      rw [norm_mul,scaleNorm _ _ (enn _)]
      exact hx
    simpa only [Complex.ofReal_zero] using (ray_diff z i).ofReal
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ ht

theorem radiation_shift (hn : 2 ≤ n) (hk : 0 < k) (hu : Fast u) (hr : Radiates k u)
    (z : Point n) : Radiates k (fun x => u (x-z)) := by
  refine ⟨((goes_sub z).eventually hr.smooth).mono fun _ h => reg_shift _ h,?_⟩
  have he := (hr.limit.comp (goes_sub z)).add (direction_error hn hk hu hr z)
  rw [add_zero,tendsto_zero_iff_norm_tendsto_zero] at he
  have ht := ((ratio_sub z).rpow_const (p := spread n) (.inl one_ne_zero)).mul he
  rw [mul_zero] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply ht.congr'
  filter_upwards [(goFar.comp (goes_sub z)).eventually (eventually_gt_atTop 0)] with x hx
  simp only [Function.comp_apply] at hx ⊢
  unfold rad D
  rw [← mul_add,map_sub,sub_add_sub_cancel',fderiv_comp_sub,norm_mul,norm_mul,
    scaleNorm _ _ (enn _),scaleNorm _ _ (enn _),Real.div_rpow (enn _) hx.le,
    ← mul_assoc,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne']
end Move
end Passive
end
