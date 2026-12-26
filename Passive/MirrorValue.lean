import Passive.MirrorPoint

/-! The interior and exterior limits agree, without a boundary value formula for F. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open TraceAux

lemma mirror_bound (R : Radial n k) (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ r h : ℝ, 0 < r → r ≤ 3 → 1/2 ≤ h → h < 1 →
      ‖R.f (a*r) - R.f (a*(h*r))‖ ≤ C * (1-h) * (r^(n-2))⁻¹ := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := a*3)).exists_bound_of_continuousOn
    ((lead_cont R).mono Icc_subset_Ici_self)
  have hb : 0 < B := by
    have h := hB 0 ⟨le_rfl,by positivity⟩
    simp only [lead_zero,norm_one] at h
    exact zero_lt_one.trans_le h
  refine ⟨B * a / (a/2)^(n-1), by positivity,fun r h hr hr3 hh hh' => ?_⟩
  have hp : 0 < h := by linarith
  have hv : a*(h*r) ≤ a*r :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr.le hh'.le) ha.le
  have hm : a/2*r ≤ a*(h*r) := by
    linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ a*r by positivity)]
  let P := Icc (a*(h*r)) (a*r)
  have hD (y : ℝ) (hy : y ∈ P) :
      ‖deriv R.f y‖ ≤ B / (a/2*r)^(n-1) := by
    have hpos : 0 < y := lt_of_lt_of_le (by positivity) hy.1
    have h := hB y ⟨hpos.le,hy.2.trans (by gcongr)⟩
    simp only [lead,complete,if_neg hpos.ne',norm_neg,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_of_nonneg hpos.le] at h
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (hm.trans hy.1) _) (norm_nonneg _)).trans h
  have hf (y : ℝ) (hy : y ∈ P) : DifferentiableAt ℝ R.f y :=
    (fsmooth R (lt_of_lt_of_le (by positivity) hy.1)).differentiableAt (by simp)
  apply (Convex.norm_image_sub_le_of_norm_deriv_le hf hD (convex_Icc _ _)
    (left_mem_Icc.mpr hv) (right_mem_Icc.mpr hv)).trans_eq
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hv),mul_pow,
    show r^(n-1) = r^(n-2)*r by rw [← pow_succ]; congr 1; omega]
  field_simp

lemma mirror_limit (R : Radial n k) (hn : 2 ≤ n)
    (b : Ball n) (f : Density n) (v : Sph n) :
    Tendsto (fun x => single R (data hn) b f (rim b x) -
      single R (data hn) b f (rim b (reflect x))) (spatial v) (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := mirror_bound R hn b.radius_pos
  have ht : Tendsto (fun x => ‖f‖ * C * (1-scale x)) (spatial v) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (spatial_scale v)).const_mul (‖f‖ * C)
  apply squeeze_zero_norm' _ ht
  filter_upwards [spatial_close v] with x hx
  obtain ⟨ho,hs,hd⟩ := hx
  let t := ‖f‖ * C * (1-scale x)
  have hl := scale_lt ho
  have hpos : 0 ≤ t :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hl.le)
  have h1 := single_int R (data hn) b f (outer_away b (rim_outside b ho))
  have h2 := single_int R (data hn) b f (away_inner (reflect_inside b ho))
  have hw := Spherical.weak_bound hn ho.le
  simp only [single,avg,mono,smul_eq_mul]
  rw [← integral_sub h1 h2]
  apply (norm_integral_le_of_norm_le (hw.integrable.const_mul t) ?_).trans
  · rw [integral_const_mul]
    exact mul_le_of_le_one_right hpos hw.bound
  filter_upwards with u
  rw [← mul_sub,norm_mul,pole,pole,delta_len,delta_len,coord_rim,coord_rim,reflect_dist ho]
  refine (mul_le_mul (f.norm_coe_le_norm u) (h _ _ (Spherical.dist_pos ho u)
    (hd u) hs hl) (norm_nonneg _) (norm_nonneg _)).trans_eq ?_
  simp only [t,Spherical.weak,mul_assoc]
end Boundary
end Passive
end
