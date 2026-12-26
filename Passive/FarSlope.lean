import Passive.RelData

/-! Support, sign and scale of the gradient of a squared radial cutoff. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open Energy
variable {M R : ℝ}
variable {x : Point n} {a b : ℝ}

lemma slope_vanishes (ha : 0 < a) (hab : a < b) (hx : x ∉ Closure.shell n a b) :
    slope a b x = 0 := by
  rcases lt_or_ge (euclidean x) a with hl | hl
  · have hs : dot x x < a^2 := by rw [← euclidean_sq]; nlinarith [enn x]
    have h : profile a b =ᶠ[𝓝 (dot x x)] (fun _ => 1) := by
      filter_upwards [Iio_mem_nhds hs] with r hr
      exact profile_inner ha hab (le_of_lt hr)
    simp [slope, h.deriv_eq]
  · have hr : b < euclidean x := lt_of_not_ge (fun hh => hx ⟨hl,hh⟩)
    have hs : b^2 ≤ dot x x := by
      rw [← euclidean_sq]
      exact pow_le_pow_left₀ (ha.trans hab).le hr.le _
    simp [slope, cutoff, profile_outer ha hab hs]

lemma slope_nonpositive (ha : 0 < a) (hab : a < b) (x : Point n) : slope a b x ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _)) (profile_nonpos ha hab _)

lemma profile_slope_bound (hM : ∀ y, deriv Real.smoothTransition y ≤ M)
    (ha : 0 < a) (hab : a < b) (s : ℝ) :
    -deriv (profile a b) s * (b^2 - a^2) ≤ M := by
  have hp : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  let y := (b^2 - s) / (b^2 - a^2)
  have hh : HasDerivAt (profile a b)
      (deriv Real.smoothTransition y * (-1 / (b^2 - a^2))) s :=
    (hp.differentiable one_ne_zero y).hasDerivAt.comp s
      (((hasDerivAt_id' s).const_sub (b^2)).div_const _)
  have hd : 0 < b^2 - a^2 := by nlinarith
  rw [hh.deriv]
  exact le_of_eq_of_le (by field_simp) (hM y)

lemma slope_annulus (hM : ∀ y, deriv Real.smoothTransition y ≤ M)
    (hR : 0 < R) (hx : euclidean x ≤ 2*R) :
    -slope R (2*R) x * euclidean x ^ 2 ≤ 16 * M := by
  have hab : R < 2*R := by linarith
  have hd := neg_nonneg.mpr (profile_nonpos hR hab (dot x x))
  have hr : euclidean x^2 ≤ 4*((2*R)^2 - R^2) := by
    nlinarith [pow_le_pow_left₀ (enn x) hx 2]
  have h₁ : -deriv (profile R (2*R)) (dot x x) * euclidean x ^ 2 ≤ 4*M := by
    have h₂ := profile_slope_bound hM hR hab (dot x x)
    linear_combination mul_le_mul_of_nonneg_left hr hd + 4 * h₂
  have hcut : 4 * cutoff R (2*R) x ≤ 4 :=
    mul_le_of_le_one_right (by norm_num) (Real.smoothTransition.le_one _)
  rw [slope, ← mul_neg, mul_assoc, show (16:ℝ) * M = 4*(4*M) by ring]
  exact mul_le_mul hcut h₁ (mul_nonneg hd (sq_nonneg _)) (by norm_num)

lemma spread_power {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (r ^ spread n)^2 * r = r^n := by
  rw [sq, ← Real.rpow_add hr, ← Real.rpow_add_one hr.ne',
    show spread n + spread n + 1 = (n:ℝ) by unfold spread; ring, Real.rpow_natCast]

lemma radial_D_eq (hx : 0 < euclidean x) (u : Point n → ℂ) :
    D x u x = (euclidean x:ℂ) * D (ray x) u x := by
  unfold D
  rw [← Complex.real_smul, ← map_smul, rayMul hx]

lemma pair_flux_current (ha : 0 < a) (hab : a < b) (hx : 0 < euclidean x)
    (α : ℝ) (u v : Point n → ℂ) :
    ‖pairFlux a b u v x‖ + α * current (cutoff a b) u x =
    -slope a b x * euclidean x *
      (‖v x * D (ray x) u x - u x * D (ray x) v x‖ - α * flux (u x) (D (ray x) u x)) := by
  have hf : radialFlux u x = euclidean x * flux (u x) (D (ray x) u x) := by
    change flux (u x) (D x u x) = _
    rw [radial_D_eq hx, flux, mul_left_comm]
    simp [Complex.mul_im, flux]
  have hb : pairFlux a b u v x =
      (slope a b x : ℂ) * euclidean x *
        (v x * D (ray x) u x - u x * D (ray x) v x) := by
    rw [pairFlux, radial_D_eq hx, radial_D_eq hx]
    ring
  rw [hb, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonpos (slope_nonpositive ha hab _), abs_of_pos hx,
    radial_current, hf, ← slope]
  ring

end Conservation
end Passive
end
