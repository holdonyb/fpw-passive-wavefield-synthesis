import Passive.PhysData
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}

namespace RadialKernel

variable {a r t x y : ℝ} {m : ℕ}

def shift (k t : ℝ) : ℂ := (t : ℂ) - 2 * I * k

def rate (k t : ℝ) : ℂ := I*k - t

def aux (a k : ℝ) (m : ℕ) (t : ℝ) : ℂ :=
  rate k t ^ m * shift k t ^ (a : ℂ)

def density (a k : ℝ) (m : ℕ) (r t : ℝ) : ℂ :=
  Complex.exp (rate k t * r) * (t ^ a : ℝ) * aux a k m t

def laplace (a k : ℝ) (m : ℕ) (r : ℝ) : ℂ :=
  ∫ t in Ioi (0:ℝ), density a k m r t

def scaled (a k : ℝ) (m : ℕ) (u t : ℝ) : ℂ :=
  ((Real.exp (-t) * t ^ a : ℝ) : ℂ) * aux a k m (u*t)

def envelope (a b k r t : ℝ) : ℝ :=
  t ^ a * (t + 2*k) ^ b * Real.exp (-r*t)

lemma shift_re (k t : ℝ) : (shift k t).re = t := by
  simp [shift]

lemma shift_im (k t : ℝ) : (shift k t).im = -(2*k) := by
  simp [shift]

lemma shift_nonzero (ht : 0 < t) (k : ℝ) : shift k t ≠ 0 := by
  exact fun e => ht.ne' (by simpa [shift_re] using congrArg Complex.re e)

lemma shift_mem (ht : 0 < t) (k : ℝ) : shift k t ∈ Complex.slitPlane := by
  exact Or.inl (by simpa [shift_re])

lemma norm_shift_lower (hk : 0 ≤ k) (t : ℝ) : 2*k ≤ ‖shift k t‖ := by
  simpa [shift_im, abs_of_nonneg hk] using Complex.abs_im_le_norm (shift k t)

lemma norm_shift_upper (hk : 0 ≤ k) (ht : 0 ≤ t) : ‖shift k t‖ ≤ t + 2*k := by
  unfold shift
  refine (norm_sub_le _ _).trans ?_
  simp [abs_of_nonneg ht, abs_of_nonneg hk]

lemma norm_rate_le (k t : ℝ) : ‖rate k t‖ ≤ ‖shift k t‖ := by
  have h : ‖rate k t‖^2 ≤ ‖shift k t‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, shift_re, shift_im]
    simp [rate]
    nlinarith [sq_nonneg k]
  nlinarith [norm_nonneg (rate k t), norm_nonneg (shift k t)]

lemma norm_aux_le_rpow (a k : ℝ) (m : ℕ) (ht : 0 < t) :
    ‖aux a k m t‖ ≤ ‖shift k t‖ ^ (a + m) := by
  rw [Real.rpow_add (norm_pos_iff.mpr (shift_nonzero ht k)), Real.rpow_natCast,
    aux, norm_mul, norm_pow, Complex.norm_cpow_real, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_rate_le k t) m)
    (by positivity)

lemma norm_aux_one_le (ha : -1 < a) (hk : 0 ≤ k) (ht : 0 < t) :
    ‖aux a k 1 t‖ ≤ (t + 2*k) ^ (a+1) := by
  refine (norm_aux_le_rpow a k 1 ht).trans ?_
  rw [Nat.cast_one]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_shift_upper hk ht.le) (by linarith)

lemma norm_aux_le (ha : -1 < a) (hk : 0 < k) (ht : 0 < t) (m : ℕ) :
    ‖aux a k m t‖ ≤ (2*k)⁻¹ * (t + 2*k) ^ (a+m+1) := by
  refine (norm_aux_le_rpow a k m ht).trans ?_
  rw [le_inv_mul_iff₀ (by positivity : 0 < 2*k)]
  refine (mul_le_mul_of_nonneg_right (norm_shift_lower hk.le t) (by positivity :
    0 ≤ ‖shift k t‖ ^ (a + m))).trans ?_
  rw [mul_comm, ← Real.rpow_add_one (norm_pos_iff.mpr (shift_nonzero ht k)).ne']
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_shift_upper hk.le ht.le)
    (by linarith [(Nat.cast_nonneg (α := ℝ) m)])

lemma norm_density (a k : ℝ) (m : ℕ) (r : ℝ) (ht : 0 < t) :
    ‖density a k m r t‖ = Real.exp (-r*t) * t ^ a * ‖aux a k m t‖ := by
  rw [density, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ t^a)]
  simp [rate, mul_comm]

lemma shift_power_bound {b : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ b) (ht : 0 < t) :
    (t + 2*k)^b ≤ (1 + 2*k)^b * (1 + t^b) := by
  rcases le_total t 1 with h|h
  · exact (Real.rpow_le_rpow (by positivity) (add_le_add_left h (2*k)) hb).trans
      (le_mul_of_one_le_right (by positivity) (by simp; positivity))
  · have h₁ : t + 2*k ≤ (1+2*k)*t := by nlinarith
    refine (Real.rpow_le_rpow (by positivity) h₁ hb).trans ?_
    rw [Real.mul_rpow (by positivity : 0 ≤ 1+2*k) ht.le]
    gcongr
    linarith

lemma env_bound {b : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ b) (ht : 0 < t) (a r : ℝ) :
    ‖envelope a b k r t‖ ≤ (1 + 2*k)^b *
      (t^a * Real.exp (-r*t) + t^(a+b) * Real.exp (-r*t)) := by
  unfold envelope
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_add ht]
  calc
    _ ≤ t^a * ((1+2*k)^b * (1+t^b)) * Real.exp (-r*t) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (shift_power_bound hk hb ht) (by positivity)) (by positivity)
    _ = _ := by ring

lemma integrable_env {b : ℝ} (ha : -1 < a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hr : 0 < r) :
    IntegrableOn (envelope a b k r) (Ioi 0) := by
  have hi (c : ℝ) (hc : -1 < c) :
      IntegrableOn (fun t : ℝ => t^c * Real.exp (-r*t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow hc (le_refl (1:ℝ)) hr
  have hcont : ContinuousOn (envelope a b k r) (Ioi 0) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    change 0 < t at ht
    unfold envelope
    refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_
    · exact continuousAt_id.rpow_const (.inl ht.ne')
    · exact (continuousAt_id.add continuousAt_const).rpow_const (.inr hb)
    · fun_prop
  apply Integrable.mono' (((hi a ha).add (hi (a+b) (by linarith))).const_mul
    ((1 + 2*k)^b)) (hcont.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact env_bound hk hb ht a r

lemma aux_cont (a k : ℝ) (m : ℕ) (ht : 0 < t) : ContinuousAt (aux a k m) t := by
  unfold aux
  refine ContinuousAt.mul ?_ (ContinuousAt.cpow ?_ continuousAt_const (shift_mem ht k))
  · unfold rate
    fun_prop
  · unfold shift
    fun_prop

lemma density_meas (a k : ℝ) (m : ℕ) (r : ℝ) :
    AEStronglyMeasurable (density a k m r) (volume.restrict (Ioi 0)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  apply ContinuousAt.continuousWithinAt
  unfold density
  refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) (aux_cont a k m ht)
  · unfold rate
    fun_prop
  · exact Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_id.rpow_const (p := a) (.inl ht.ne'))

lemma density_bound (ha : -1 < a) (hk : 0 < k) (ht : 0 < t) (m : ℕ)
    (hr : x ≤ r) :
    ‖density a k m r t‖ ≤ (2*k)⁻¹ * envelope a (a + m + 1) k x t := by
  rw [norm_density _ _ _ _ ht, envelope]
  calc
    _ ≤ Real.exp (-x*t) * t^a * ((2*k)⁻¹ * (t + 2*k)^(a+m+1)) := by
      apply mul_le_mul _ (norm_aux_le ha hk ht m) (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    _ = _ := by ring

lemma density_integrable (ha : -1 < a) (hk : 0 < k) (hr : 0 < r) (m : ℕ) :
    IntegrableOn (density a k m r) (Ioi 0) := by
  have hb : 0 ≤ a + m + 1 := by linarith [(Nat.cast_nonneg (α := ℝ) m)]
  apply Integrable.mono' ((integrable_env ha hb hk.le hr).const_mul ((2*k)⁻¹))
    (density_meas a k m r)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact density_bound ha hk ht m le_rfl

end RadialKernel
end Physical
end Passive
end
