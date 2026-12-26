import Passive.RadialAvg

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}

namespace RadialKernel

variable {a r t x y : ℝ} {m : ℕ}

lemma cpow_pos_smul {z : ℂ} (hr : 0 < r) (hz : z ≠ 0) (a : ℝ) :
    ((r:ℂ) * z) ^ (a:ℂ) = ((r^a:ℝ):ℂ) * z ^ (a:ℂ) := by
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.ofReal_cpow hr.le, Complex.cpow_def_of_ne_zero (mul_ne_zero hr' hz),
    Complex.log_ofReal_mul hr hz, Complex.ofReal_log hr.le, add_mul, Complex.exp_add,
    Complex.cpow_def_of_ne_zero hr', Complex.cpow_def_of_ne_zero hz]

lemma aux_rescale (a k : ℝ) (m : ℕ) (hr : 0 < r) (ht : 0 < t) :
    aux a (r*k) m (r*t) = ((r^(a+m:ℝ):ℝ):ℂ) * aux a k m t := by
  have h₁ : shift (r*k) (r*t) = (r:ℂ) * shift k t := by
    unfold shift
    push_cast
    ring
  have h₂ : rate (r*k) (r*t) = (r:ℂ) * rate k t := by
    unfold rate
    push_cast
    ring
  rw [aux, aux, h₁, h₂, mul_pow, cpow_pos_smul hr (shift_nonzero ht k),
    Real.rpow_add hr, Real.rpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

lemma avg_rescale (a k : ℝ) (m : ℕ) (hr : 0 < r) :
    avg a (r*k) m 1 = ((r^(a+m:ℝ):ℝ):ℂ) * avg a k m r⁻¹ := by
  rw [avg, avg, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  change 0 < t at ht
  simp only [scaled, one_mul]
  rw [mul_left_comm (((r^(a + m : ℝ) : ℝ) : ℂ)) _ _, ← aux_rescale a k m hr (mul_pos (inv_pos.mpr hr) ht)]
  rw [mul_inv_cancel_left₀ hr.ne']

lemma density_rescale (a k : ℝ) (m : ℕ) (hr : 0 < r) (ht : 0 < t) :
    ((r^a:ℝ):ℂ) * density a k m r t = cis k r * scaled a k m r⁻¹ (r*t) := by
  rw [density, scaled, inv_mul_cancel_left₀ hr.ne', Real.mul_rpow hr.le ht.le, cis]
  have h : rate k t * r = I*k*(r:ℂ) + ((-(r*t) : ℝ):ℂ) := by
    unfold rate
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp]
  ring

lemma rescale_far (a k : ℝ) (m : ℕ) (hr : 0 < r) :
    ((r^(a+1):ℝ):ℂ) * laplace a k m r = cis k r * avg a k m r⁻¹ := by
  have h : ((r^a:ℝ):ℂ) * laplace a k m r =
      cis k r * ∫ t in Ioi (0:ℝ), scaled a k m r⁻¹ (r*t) := by
    rw [laplace, ← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => density_rescale a k m hr ht
  rw [integral_comp_mul_left_Ioi _ _ hr, mul_zero, Complex.real_smul, Complex.ofReal_inv] at h
  rw [Real.rpow_add_one hr.ne', Complex.ofReal_mul, mul_comm _ (r:ℂ), mul_assoc, h, avg]
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

lemma rescale_near (a k : ℝ) (m : ℕ) (hr : 0 < r) :
    ((r^(2*a+m+1:ℝ):ℝ):ℂ) * laplace a k m r = cis k r * avg a (r*k) m 1 := by
  rw [show 2*a+(m:ℝ)+1 = (a+m)+(a+1) by ring, Real.rpow_add hr, Complex.ofReal_mul,
    mul_assoc, rescale_far a k m hr, avg_rescale a k m hr]
  ring

lemma cis_cancel (k r : ℝ) : cis (-k) r * cis k r = 1 := by
  simp only [cis, Complex.ofReal_neg, mul_neg, neg_mul, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero]

lemma cis_zero (k : ℝ) : Tendsto (cis k) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous (cis k) := by unfold cis; fun_prop
  simpa [cis] using h.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))

lemma laplace_near (ha : -1 < a) (hk : 0 < k) (hb : 0 ≤ a + (m : ℝ)) :
    Tendsto (fun r : ℝ => ((r^(2*a+m+1:ℝ):ℝ):ℂ) * laplace a k m r)
      (𝓝[>] 0) (𝓝 ((-1:ℂ)^m * (Real.Gamma (2*a+m+1) : ℂ))) := by
  have h := (cis_zero k).mul (near_avg ha hk hb)
  rw [one_mul, avg_near_val (by linarith : 0 < 2*a + (m:ℝ) + 1)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (rescale_near a k m hr).symm

lemma laplace_far (ha : -1 < a) (hk : 0 < k) (m : ℕ) :
    Tendsto (fun r : ℝ => ((r^(a+1):ℝ):ℂ) * cis (-k) r * laplace a k m r)
      atTop (𝓝 ((Real.Gamma (a+1):ℂ) * aux a k m 0)) := by
  have h := (far_avg ha hk m).comp tendsto_inv_atTop_nhdsGT_zero
  rw [avg_far_val ha k m] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  dsimp only [Function.comp_apply]
  rw [mul_comm _ (cis _ _), mul_assoc, rescale_far _ _ _ hr, ← mul_assoc,
    cis_cancel, one_mul]

end RadialKernel
end Physical
end Passive
end
