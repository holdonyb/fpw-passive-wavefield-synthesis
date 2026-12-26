import Passive.RadialODE

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}

namespace RadialKernel

variable {a r t x y : ℝ} {m : ℕ}

def avg (a k : ℝ) (m : ℕ) (u : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), scaled a k m u t

lemma scaled_meas (a k : ℝ) (m : ℕ) (hu : 0 < x) :
    AEStronglyMeasurable (scaled a k m x) (volume.restrict (Ioi 0)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  apply ContinuousAt.continuousWithinAt
  unfold scaled
  refine ContinuousAt.mul ?_ ((aux_cont a k m (mul_pos hu ht)).comp
    (continuousAt_const.mul continuousAt_id))
  apply Complex.continuous_ofReal.continuousAt.comp
  exact ContinuousAt.mul (by fun_prop) (continuousAt_id.rpow_const (p := a) (.inl ht.ne'))

lemma norm_scaled (a k : ℝ) (m : ℕ) (u : ℝ) (ht : 0 < t) :
    ‖scaled a k m u t‖ = Real.exp (-t) * t^a * ‖aux a k m (u*t)‖ := by
  rw [scaled, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma near_bound (hb : 0 ≤ a + (m : ℝ)) (hk : 0 < k) (ht : 0 < t)
    (hr : r ∈ Ioo (0:ℝ) 1) :
    ‖scaled a (r*k) m 1 t‖ ≤ envelope a (a+m) k 1 t := by
  rw [norm_scaled _ _ _ _ ht, one_mul, envelope, neg_mul, one_mul]
  have hu : ‖shift (r*k) t‖ ≤ t + 2*k := by
    exact (norm_shift_upper (mul_nonneg hr.1.le hk.le) ht.le).trans (by nlinarith [hr.2])
  rw [mul_comm (_ * _) (Real.exp _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_aux_le_rpow a (r*k) m ht).trans
    (Real.rpow_le_rpow (norm_nonneg _) hu hb)) (by positivity)

lemma far_bound (ha : -1 < a) (hk : 0 < k) (ht : 0 < t) (m : ℕ)
    (hu : x ∈ Ioo (0:ℝ) 1) :
    ‖scaled a k m x t‖ ≤ (2*k)⁻¹ * envelope a (a + m + 1) k 1 t := by
  rw [norm_scaled _ _ _ _ ht, envelope, neg_mul, one_mul]
  have hb : 0 ≤ a + m + 1 := by linarith [(Nat.cast_nonneg (α := ℝ) m)]
  have hle : x*t+2*k ≤ t+2*k := by nlinarith [hu.2]
  calc
    _ ≤ Real.exp (-t) * t^a * ((2*k)⁻¹ * (t+2*k)^(a+m+1)) := by
      refine mul_le_mul_of_nonneg_left ((norm_aux_le ha hk (mul_pos hu.1 ht) m).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by positivity)
      exact Real.rpow_le_rpow (by have := hu.1; positivity) hle hb
    _ = _ := by ring

lemma near_avg (ha : -1 < a) (hk : 0 < k) (hb : 0 ≤ a + (m : ℝ)) :
    Tendsto (fun r : ℝ => avg a (r*k) m 1) (𝓝[>] 0) (𝓝 (avg a 0 m 1)) := by
  unfold avg
  apply tendsto_integral_filter_of_dominated_convergence (envelope a (a+m) k 1)
  · exact Eventually.of_forall fun _ => scaled_meas _ _ _ zero_lt_one
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact near_bound hb hk ht hr
  · exact integrable_env ha hb hk.le zero_lt_one
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h : ContinuousAt (fun r : ℝ => scaled a (r*k) m 1 t) 0 := by
      simp only [scaled, one_mul, aux]
      exact continuousAt_const.mul (ContinuousAt.mul (by unfold rate; fun_prop)
        (ContinuousAt.cpow (by unfold shift; fun_prop) continuousAt_const (shift_mem ht _)))
    simpa only [zero_mul] using (h.continuousWithinAt (s := Ioi 0)).tendsto

lemma far_avg (ha : -1 < a) (hk : 0 < k) (m : ℕ) :
    Tendsto (avg a k m) (𝓝[>] 0) (𝓝 (avg a k m 0)) := by
  unfold avg
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => (2*k)⁻¹ * envelope a (a+m+1) k 1 t)
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact scaled_meas _ _ _ hx.1
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact far_bound ha hk ht m hx
  · exact (integrable_env ha (by linarith [(Nat.cast_nonneg (α := ℝ) m)])
      hk.le zero_lt_one).const_mul _
  · filter_upwards with t
    have h : ContinuousAt (fun x : ℝ => scaled a k m x t) 0 := by
      unfold scaled aux
      exact continuousAt_const.mul (ContinuousAt.mul (by unfold rate; fun_prop)
        (ContinuousAt.cpow (by unfold shift; fun_prop) continuousAt_const (shift_mem_of_k hk _)))
    exact (h.continuousWithinAt (s := Ioi 0)).tendsto

lemma avg_near_val (hs : 0 < 2*a + (m : ℝ) + 1) :
    avg a 0 m 1 = (-1 : ℂ)^m * ((Real.Gamma (2*a+m+1)) : ℂ) := by
  rw [avg, Real.Gamma_eq_integral hs, ← integral_complex_ofReal, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  change 0 < t at ht
  simp only [scaled, aux, rate, shift, one_mul, Complex.ofReal_zero, mul_zero, zero_sub,
    sub_zero, add_sub_cancel_right]
  rw [show 2*a + (m:ℝ) = a + a + m by ring, Real.rpow_add ht,
    Real.rpow_add ht, Real.rpow_natCast, ← Complex.ofReal_cpow ht.le]
  push_cast
  rw [neg_eq_neg_one_mul (t : ℂ), mul_pow]
  ring

lemma avg_far_val (ha : -1 < a) (k : ℝ) (m : ℕ) :
    avg a k m 0 = (Real.Gamma (a+1) : ℂ) * aux a k m 0 := by
  rw [avg, Real.Gamma_eq_integral (by linarith : 0 < a + 1), ← integral_complex_ofReal,
    ← integral_mul_const]
  simp only [scaled, zero_mul, add_sub_cancel_right]

end RadialKernel
end Physical
end Passive
end
