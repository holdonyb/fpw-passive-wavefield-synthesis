import Passive.FarSlope

/-! The integrated exterior current and radiation condition force the paired
flux to vanish at infinity. The test field only needs the two scaled bounds. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open Energy
open scoped ComplexConjugate
variable {t C A M R : ℝ}

/-- The Sommerfeld error controls the deficit in the imaginary flux. -/
lemma flux_deficit (k : ℝ) (u U : ℂ) :
    k * ‖u‖^2 - flux u U ≤ ‖u‖ * ‖U - I * k * u‖ := by
  have h := Complex.im_le_norm (conj u * (I * k * u - U))
  rw [norm_mul, Complex.norm_conj, norm_sub_rev, mul_sub,
    mul_left_comm, mul_comm (conj u), Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  simpa [-Complex.ofReal_pow, flux, Complex.mul_im, Complex.mul_re] using h

/-- Complete a square with the *same* small parameter as the radiation error. -/
lemma amplitude_by_flux (hk : 0 < k) (ht : 0 < t) (hA : 0 < A)
    (u U : ℂ) (hs : A * ‖U - I * k * u‖ ≤ k*t) :
    A * ‖u‖ ≤ t + A^2 * flux u U / (k*t) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (mul_pos hk ht)]
  have h₁ := mul_le_mul_of_nonneg_left (flux_deficit k u U) (sq_nonneg A)
  have h₂ := mul_le_mul_of_nonneg_left hs (mul_nonneg hA.le (norm_nonneg u))
  have h₃ := mul_nonneg hk.le (sq_nonneg (A * ‖u‖ - t))
  linear_combination h₁ + h₂ + h₃

/-- Uniform comparison with one scalar coefficient for the entire annulus. -/
lemma bilinear_by_flux (hk : 0 < k) (ht : 0 < t) (hC : 0 < C) (hA : 0 < A)
    (u U v V : ℂ) (hs : A * ‖U - I * k * u‖ ≤ k*t)
    (hv : A * ‖v‖ ≤ C) (hV : A * ‖V‖ ≤ C) :
    A^2 * (‖v * U - u * V‖ - C * (k+1) / (k*t) * flux u U) ≤ C * (2*k+1) * t := by
  have hU : A * ‖U‖ ≤ k*t + k*(A * ‖u‖) := by
    have hu := norm_le_norm_sub_add U (I * k * u)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hk] at hu
    exact (mul_le_mul_of_nonneg_left hu hA.le).trans
      (by rw [mul_add, mul_left_comm A k]; exact add_le_add_left hs _)
  have hmain : A^2 * ‖v * U - u * V‖ ≤ C * k * t + C * (k+1) * (A * ‖u‖) := by
    have h₁ := norm_sub_le (v * U) (u * V)
    rw [norm_mul, norm_mul] at h₁
    have h₂ := mul_le_mul hv hU (by positivity) hC.le
    have h₃ := mul_le_mul_of_nonneg_left hV (mul_nonneg hA.le (norm_nonneg u))
    linear_combination A^2 * h₁ + h₂ + h₃
  have hw := mul_le_mul_of_nonneg_left (amplitude_by_flux hk ht hA u U hs)
    (by positivity : 0 ≤ C * (k+1))
  linear_combination hmain + hw

variable {x : Point n} {u v : Point n → ℂ} {c : Configuration n}

/-- On the shell the signed current absorbs the possibly large part of the
absolute bilinear flux. The remaining term scales as the reciprocal volume. -/
lemma annulus_pair_le (hk : 0 < k) (ht : 0 < t) (hC : 0 < C) (hM : 0 < M)
    (hd : ∀ y, deriv Real.smoothTransition y ≤ M)
    (hR : 0 < R) (hx : x ∈ Closure.shell n R (2*R))
    (hs : ‖((euclidean x ^ spread n : ℝ) : ℂ) *
      (D (ray x) u x - I * k * u x)‖ < k*t)
    (hv : euclidean x ^ spread n * ‖v x‖ ≤ C ∧
      euclidean x ^ spread n * ‖D (ray x) v x‖ ≤ C) :
    ‖pairFlux R (2*R) u v x‖ + C * (k+1) / (k*t) * current (cutoff R (2*R)) u x ≤
      16 * M * (C * (2*k+1) * t) / R^n := by
  have hab : R < 2*R := by linarith
  have hr := hR.trans_le hx.1
  have hA := Real.rpow_pos_of_pos hr (spread n)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA] at hs
  have he := bilinear_by_flux hk ht hC hA _ _ _ _ hs.le hv.1 hv.2
  have hsl := neg_nonneg.mpr (slope_nonpositive hR hab x)
  have hb := (mul_le_mul_of_nonneg_left he (mul_nonneg hsl (sq_nonneg (euclidean x)))).trans
    (mul_le_mul_of_nonneg_right (slope_annulus hd hR hx.2) (by positivity))
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (pow_pos hR n)
    (pow_le_pow_left₀ hR.le hx.1 n))
  rw [le_div_iff₀ (pow_pos hr n), pair_flux_current hR hab hr, ← spread_power hr n]
  exact le_of_eq_of_le (by ring) hb

/-- Integrate the comparison. The product norm on `Point n` gives an enclosing
box; the factor `Rⁿ` from its measure cancels the reciprocal volume. -/
lemma integral_annulus_le {α L : ℝ} (hL : 0 ≤ L) (hR : 0 < R)
    (hi : Integrable (current (cutoff R (2*R)) u))
    (hz : (∫ x, current (cutoff R (2*R)) u x) = 0)
    (h : ∀ x ∈ Closure.shell n R (2*R),
      ‖pairFlux R (2*R) u v x‖ + α * current (cutoff R (2*R)) u x ≤ L / R^n) :
    ‖∫ x, pairFlux R (2*R) u v x‖ ≤ 2^n * volume.real (ball (0 : Point n) 1) * L := by
  let B := closedBall (0 : Point n) (2*R)
  let f := B.indicator (fun _ => L / R^n)
  have hB : MeasurableSet B := measurableSet_closedBall
  have hf : Integrable f := (integrable_indicator_iff hB).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)
  have hp (x : Point n) :
      ‖pairFlux R (2*R) u v x‖ ≤ f x - α * current (cutoff R (2*R)) u x := by
    rw [le_sub_iff_add_le]
    by_cases hx : x ∈ Closure.shell n R (2*R)
    · have hxB : x ∈ B := mem_closedBall_zero_iff.mpr ((norm_le_e x).trans hx.2)
      rw [show f x = L / R^n from indicator_of_mem hxB _]
      exact h x hx
    · have h0 := slope_vanishes hR (by linarith : R < 2*R) hx
      have hn : 0 ≤ f x := indicator_nonneg (fun _ _ => div_nonneg hL (pow_pos hR n).le) _
      rw [pairFlux, radial_current, ← slope, h0]
      simpa using hn
  have hle := norm_integral_le_of_norm_le (hf.sub (hi.const_mul α)) (Eventually.of_forall hp)
  refine hle.trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub hf (hi.const_mul α), integral_const_mul, hz, mul_zero, sub_zero]
  unfold f B
  rw [integral_indicator hB, setIntegral_const, smul_eq_mul,
    Measure.addHaar_real_closedBall volume _ (by positivity : 0 ≤ 2*R),
    Module.finrank_pi, Fintype.card_fin, mul_pow]
  exact le_of_eq (by field_simp)

/-- For any bounded spherical test field at infinity the exterior paired flux
vanishes. The test field needs no conditions in a bounded region. -/
theorem far_pair (hk : 0 < k)
    (hu : ContDiffOn ℝ 2 u (exterior c))
    (he : HelmholtzEquation k u (exterior c))
    (hs : Sommerfeld n k u) (h : SoundSoft c u)
    (hv : WaveBound v) :
    Tendsto (fun R : ℝ => ∫ x, pairFlux R (2*R) u v x) atTop (𝓝 0) := by
  obtain ⟨C,hC,B,hB⟩ := hv
  obtain ⟨M,hM,hd⟩ := transition_bound
  obtain ⟨P,hP⟩ := exterior_far c
  let Q := 2^n * volume.real (ball (0 : Point n) 1) * (16 * M * (C * (2*k+1)))
  have hQ : 0 ≤ Q := by
    have : 0 ≤ volume.real (ball (0 : Point n) 1) := measureReal_nonneg
    unfold Q
    positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let t := ε / (Q+1)
  have ht : 0 < t := by unfold t; positivity
  have hsmall : Q*t < ε := by
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right (show Q < Q+1 by linarith) ht)
    unfold t
    field_simp
  obtain ⟨S,hS,hs'⟩ := hs (k*t) (mul_pos hk ht)
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop P, eventually_ge_atTop S]
    with R hBR hPR hSR
  have hR := hS.trans_le hSR
  have hab : R < 2*R := by linarith
  have hshell : Closure.shell n R (2*R) ⊆ exterior c :=
    fun x hx => hP x (hPR.trans hx.1)
  obtain ⟨hi,hz⟩ := exterior_current (cutoff_c2 n R (2*R)) (cutoff_compact hR hab n)
    (cutoff_flat hR hab hshell) hu he h
  have hb := integral_annulus_le (v := v) (by positivity : 0 ≤ 16 * M * (C * (2*k+1) * t))
    hR hi hz (fun x hx => annulus_pair_le hk ht hC hM hd hR hx (hs' x (hSR.trans hx.1))
      (hB x (hBR.trans hx.1)))
  rw [dist_zero_right]
  exact hb.trans_lt (lt_of_eq_of_lt (by unfold Q; ring) hsmall)

end Conservation
end Passive
end
