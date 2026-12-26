import Passive.Transfer

/-! Gaussian approximate identity and the dual support theorem for Helmholtz fields. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
namespace Passive
namespace Runge
variable {n : ℕ} {K : Set (Point n)} [CompactSpace K] {k : ℝ}
open Complex (I)

variable {f : Point n → ℂ} {L : Functional K} {j : Fin n}

def restriction (K : Set (Point n)) (f : Point n → ℂ) (hf : Continuous f) : C(K, ℂ) :=
  ⟨fun x => f x.val,hf.comp continuous_subtype_val⟩

def translated (K : Set (Point n)) (hf : Continuous f) (s : ℝ) (z : Point n) : C(K, ℂ) :=
  ⟨fun x => f (x.val - s • z),hf.comp (continuous_subtype_val.sub continuous_const)⟩

theorem translated_cont (K : Set (Point n)) (hf : Continuous f) :
    Continuous (fun p : ℝ × Point n => translated K hf p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℝ × Point n) × K => f (p.2.val - p.1.1 • p.1.2))
  exact hf.comp ((continuous_subtype_val.comp continuous_snd).sub
    ((continuous_fst.fst).smul (continuous_fst.snd)))

theorem gauss_cont (t : ℝ) : Continuous (gauss (n := n) t) := by
  unfold gauss dot
  fun_prop

def smooth (K : Set (Point n)) [CompactSpace K] (hf : Continuous f) (s : ℝ) : C(K,ℂ) :=
  ∫ z : Point n, gauss (1/4) z • translated K hf s z

theorem smoothing_dom (K : Set (Point n)) [CompactSpace K] (hf : Continuous f)
    (hc : HasCompactSupport f) : ∃ g : Point n → ℝ, Integrable g ∧
      ∀ s : ℝ, ∀ z, ‖gauss (1/4) z • translated K hf s z‖ ≤ g z := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  refine ⟨_,(gauss_integrable (n := n) (show (0 : ℝ) < 1/4 by norm_num)).mul_const C, ?_⟩
  intro s z
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (gauss_pos _ _)]
  exact mul_le_mul_of_nonneg_left
    ((ContinuousMap.norm_le _ ((norm_nonneg _).trans (hC 0))).mpr fun x => hC _) (gauss_pos _ _).le

theorem smoothing_cont (K : Set (Point n)) [CompactSpace K] (hf : Continuous f)
    (hc : HasCompactSupport f) : Continuous (smooth K hf) := by
  obtain ⟨g,hg,hb⟩ := smoothing_dom K hf hc
  refine continuous_of_dominated
    (F := fun s z => gauss (1/4) z • translated K hf s z)
    ?_ (fun s => Eventually.of_forall (hb s)) hg ?_
  · intro s
    exact ((gauss_cont _).smul ((translated_cont K hf).comp
      (show Continuous (fun z : Point n => (s,z)) by fun_prop))).aestronglyMeasurable
  · filter_upwards with z
    exact continuous_const.smul ((translated_cont K hf).comp
      (show Continuous (fun s : ℝ => (s,z)) by fun_prop))

theorem smooth_zero (K : Set (Point n)) [CompactSpace K] (hf : Continuous f) :
    smooth K hf 0 = mass n (1/4) • restriction K f hf := by
  have he (z : Point n) : translated K hf 0 z = restriction K f hf := by
    ext1 x
    simp [translated, restriction]
  unfold smooth
  simp_rw [he]
  rw [integral_smul_const, gauss_integral (by norm_num)]

theorem scale_mass (n : ℕ) {s : ℝ} (hs : 0 < s) :
    s^n * mass n (s^2) = mass n 1 := by
  have h : (s^2)^((n : ℝ)/2) = s^n := by
    rw [← Real.rpow_natCast_mul hs.le, show ((2 : ℕ) : ℝ) * ((n : ℝ)/2) = n by push_cast; ring,
      Real.rpow_natCast]
  rw [mass,mass,div_one,Real.div_rpow Real.pi_pos.le (sq_nonneg s),h]
  exact mul_div_cancel₀ _ (pow_ne_zero _ hs.ne')


theorem integral_rescale (g : Point n → ℂ) {s : ℝ} (hs : 0 < s) :
    ∫ y, g y = ∫ z, s^n • g (s • z) := by
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume g s (hR := hs.le)]
  simp [Point, hs.ne']

theorem smoothing_eq (K : Set (Point n)) [CompactSpace K] (hf : Continuous f)
    (hc : HasCompactSupport f) (k : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ y, f y • kernel K k (s^2) (embed y)) =
      (mass n 1 * Real.exp (s^2*k^2)) • smooth K hf s := by
  have hi : Integrable (fun y => f y • kernel K k (s^2) (embed y)) :=
    (hf.smul (kernel_continuous K k (s^2))).integrable_of_hasCompactSupport
      (hc.smul_right (f' := fun y => kernel K k (s^2) (embed y)))
  obtain ⟨_,hg,hb⟩ := smoothing_dom K hf hc
  have hi' : Integrable (fun z => gauss (1/4) z • translated K hf s z) :=
    hg.mono' ((gauss_cont _).smul ((translated_cont K hf).comp
      (show Continuous (fun z : Point n => (s,z)) by fun_prop))).aestronglyMeasurable
      (Eventually.of_forall (hb s))
  ext1 x
  rw [ContinuousMap.integral_apply hi, ContinuousMap.smul_apply, smooth,
    ContinuousMap.integral_apply hi', ← integral_smul]
  rw [← integral_sub_left_eq_self (fun y => (f y • kernel K k (s^2) (embed y)) x) volume x.val,
    integral_rescale _ hs]
  apply integral_congr_ae
  filter_upwards with z
  simp only [ContinuousMap.smul_apply, smul_eq_mul, kernel_real, sub_sub_cancel,
    dot_scale, translated, ContinuousMap.coe_mk, gauss, Complex.real_smul]
  have he : s^2*k^2 - s^2 * dot z z / (4*s^2) = s^2*k^2 + -(1/4)*dot z z := by
    field_simp
    ring
  rw [he, Real.exp_add, ← scale_mass n hs]
  push_cast
  ring

theorem Division.pairing_limit (D : Division L k j) (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (hv : Visible K (tsupport (HelmholtzOperator k f)) j) :
    Tendsto (fun t : ℝ => ∫ y, HelmholtzOperator k f y * D.heat t (embed y))
      (𝓝[>] 0) (𝓝 0) := by
  let g := HelmholtzOperator k f
  obtain ⟨M,hM,hm⟩ := D.off_bound (operator_compact k hc).isCompact hv.disjoint
  have hi : Integrable g := (operator_cont k hf).integrable_of_hasCompactSupport
    (operator_compact k hc)
  have htend : Tendsto (fun t : ℝ => (∫ y, ‖g y‖) * (M*t)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => (∫ y, ‖g y‖) * (M*t)) := by fun_prop
    simpa using (h.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ htend
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [sub_zero, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.norm.mul_const (M*t))
  filter_upwards with y
  rw [norm_mul]
  by_cases hy : g y = 0
  · change ‖g y‖ * _ ≤ _
    simp [hy]
  · have hys : y ∈ tsupport g := subset_tsupport g (show y ∈ Function.support g from hy)
    have h := hm y hys t ht
    rw [D.zero_visible hv y hys, sub_zero] at h
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)


/-- Dual form of value approximation, with a classical compactly supported
extension. All complex-frequency, support and smoothing arguments are internal. -/
theorem KillsSphere.annihilate (hL : KillsSphere L k) (hk : 0 < k)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hv : Visible K (tsupport (HelmholtzOperator k f)) j) :
    L (restriction K f hf.continuous) = 0 := by
  obtain ⟨D⟩ := hL.division hk j
  let G (s : ℝ) := L ((mass n 1 * Real.exp (s^2*k^2)) • smooth K hf.continuous s)
  have hG : Continuous G := by
    have hs := smoothing_cont K hf.continuous hc
    unfold G
    fun_prop
  have ht : Tendsto (fun s : ℝ => s^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((show Continuous (fun s : ℝ => s^2) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with s hs using pow_pos (show 0 < s from hs) 2
  have ht' : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    apply ((D.pairing_limit hf hc hv).comp ht).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    exact (D.transfer hf hc (pow_pos hs' 2)).trans
      (congrArg L (smoothing_eq K hf.continuous hc k hs'))
  have hz : G 0 = 0 := tendsto_nhds_unique (hG.continuousWithinAt.tendsto) ht'
  unfold G at hz
  rw [smooth_zero, L.map_smul_of_tower, L.map_smul_of_tower] at hz
  have h₁ := mass_pos n one_pos
  have h₂ := mass_pos n (show 0 < (1 : ℝ)/4 by norm_num)
  exact (smul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left
    (mul_pos h₁ (Real.exp_pos _)).ne')).resolve_left h₂.ne'

end Runge
end Passive
end
