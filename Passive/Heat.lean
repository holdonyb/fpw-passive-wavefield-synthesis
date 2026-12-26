import Passive.Division
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Complex.Liouville

/-! Gaussian regularization of the divided transform and its decay in a half-space. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
namespace Passive
namespace Runge
variable {n : ℕ} {K : Set (Point n)} [CompactSpace K] {k : ℝ}
open Complex (I)

/-- Holomorphic dependence under a locally integrable bound on the values.
Cauchy's estimate supplies a bound on derivatives on a smaller disk. -/
theorem diff_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℂ → α → ℂ} (hm : ∀ z, Measurable (F z))
    (hd : ∀ a, Differentiable ℂ (fun z => F z a))
    {z : ℂ} {r : ℝ} (hr : 0 < r) {g : α → ℝ} (hg : Integrable g μ)
    (hb : ∀ᵐ a ∂μ, ∀ w ∈ ball z r, ‖F w a‖ ≤ g a) :
    DifferentiableAt ℂ (fun w => ∫ a, F w a ∂μ) z := by
  let G (w : ℂ) (a : α) := deriv (fun v => F v a) w
  have hdm : Measurable (G z) := by
    apply measurable_of_tendsto_metrizable'
      (f := fun w a => slope (fun v => F v a) z w) (𝓝[≠] z)
    · intro w
      simp only [slope_def_field]
      exact ((hm w).sub (hm z)).div_const _
    · exact tendsto_pi_nhds.mpr fun a =>
        hasDerivAt_iff_tendsto_slope.mp (hd a z).hasDerivAt
  have hi : Integrable (F z) μ := hg.mono' (hm z).aestronglyMeasurable
    (hb.mono fun a ha => ha z (mem_ball_self hr))
  have hbound : ∀ᵐ a ∂μ, ∀ w ∈ ball z (r/2), ‖G w a‖ ≤ g a / (r/2) := by
    filter_upwards [hb] with a ha
    intro w hw
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
      (hd a).diffContOnCl
    intro v hv
    apply ha
    rw [mem_ball] at hw ⊢
    rw [mem_sphere] at hv
    exact (dist_triangle v w z).trans_lt (by linarith)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (ball_mem_nhds z (half_pos hr)) (Eventually.of_forall fun w => (hm w).aestronglyMeasurable)
    hi hdm.aestronglyMeasurable hbound (hg.div_const _)
    (Eventually.of_forall fun a w _ => (hd a w).hasDerivAt)).2.differentiableAt

def gauss (t : ℝ) (ξ : Point n) := Real.exp (-t * dot ξ ξ)

def mass (n : ℕ) (t : ℝ) := (Real.pi / t) ^ ((n : ℝ) / 2)

theorem embed_gauss (t : ℝ) (ξ : Point n) : (gauss t ξ : ℂ) =
    Complex.exp (-(t : ℂ) * ∑ i, (ξ i : ℂ)^2 + ∑ i, (0 : ℂ) * (ξ i : ℂ)) := by
  simp [gauss, dot, sq, Complex.ofReal_exp]

theorem gauss_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (gauss (n := n) t) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sum_add
    (b := (t : ℂ)) (by simpa using ht) (fun _ : Fin n => 0)
  simp_rw [← embed_gauss] at h
  exact h.re

theorem gauss_integral {t : ℝ} (ht : 0 < t) :
    ∫ ξ : Point n, gauss t ξ = mass n t := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [embed_gauss]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add (b := (t : ℂ)) (by simpa using ht), mass,
    Complex.ofReal_cpow (by positivity)]
  simp


theorem mass_pos (n : ℕ) {t : ℝ} (ht : 0 < t) : 0 < mass n t :=
  Real.rpow_pos_of_pos (by positivity) _

theorem mass_decay (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => mass n t * Real.exp (-c/t)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ)/2) c hc).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)) |>.const_mul (Real.pi ^ ((n : ℝ)/2))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  simp only [Function.comp_apply, mass, div_eq_mul_inv,
    Real.mul_rpow Real.pi_pos.le (inv_pos.mpr hp).le, mul_assoc]

theorem dot_nonneg (ξ : Point n) : 0 ≤ dot ξ ξ :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem coord_le_dot (ξ : Point n) (i : Fin n) : ξ i ^ 2 ≤ dot ξ ξ := by
  rw [sq]
  exact Finset.single_le_sum (f := fun l => ξ l * ξ l)
    (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem gauss_pos (t : ℝ) (ξ : Point n) : 0 < gauss t ξ := Real.exp_pos _

theorem symbol_shift_re (k : ℝ) (j : Fin n) (ξ : Point n) (z : ℂ) :
    (symbol k (shift j ξ z)).re = k^2 - dot ξ ξ - 2 * ξ j * z.re - z.re^2 + z.im^2 := by
  unfold symbol shift
  rw [pair_add, pair_smul, pair_axis, pair_comm (embed ξ), pair_add,
    pair_smul, pair_axis, pair_embed]
  simp [embed, axis, Complex.mul_re, sq]
  ring

theorem bound_char_coordinate (j : Fin n) (K : Set (Point n)) [CompactSpace K] :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : K, |x.val j| ≤ R := by
  exact ⟨‖coord K j‖, norm_nonneg _,fun x => by
    simpa [coord] using (coord K j).norm_coe_le_norm x⟩

variable {L : Functional K} {j : Fin n}

def Division.integrand (D : Division L k j) (t : ℝ) (y : Freq n) (z : ℂ) (ξ : Point n) :=
  D.q ξ z * Complex.exp (t * symbol k (shift j ξ z) - I * pairing (shift j ξ z) y)

def Division.heat (D : Division L k j) (t : ℝ) (y : Freq n) :=
  ∫ ξ : Point n, D.integrand t y 0 ξ

theorem Division.meas (D : Division L k j) (t : ℝ) (y : Freq n) (z : ℂ) :
    Measurable (D.integrand t y z) := by
  refine (D.measurable z).mul (Continuous.measurable ?_)
  have hs := (continuous_symbol k).comp (continuous_shift j z)
  have hp : Continuous (fun ξ => pairing (shift j ξ z) y) := by
    unfold pairing shift embed
    fun_prop
  exact Complex.continuous_exp.comp
    ((continuous_const.mul hs).sub (continuous_const.mul hp))

theorem Division.shift_norm (D : Division L k j) (t : ℝ) (y : Point n) (z : ℂ)
    (ξ : Point n) : ‖D.integrand t (embed y) z ξ‖ =
      ‖D.q ξ z‖ * Real.exp (t*(k^2 - dot ξ ξ - 2*ξ j*z.re - z.re^2 + z.im^2) +
        z.im*y j) := by
  rw [integrand, norm_mul, Complex.norm_exp, shift_pair]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, symbol_shift_re]
  ring_nf


theorem Division.shift_integrable_bound (D : Division L k j) {t : ℝ} (ht : 0 < t)
    (y : Point n) (B : ℝ) : ∃ g : Point n → ℝ, Integrable g ∧
      ∀ ξ z, ‖z‖ ≤ B → ‖D.integrand t (embed y) z ξ‖ ≤ g ξ := by
  obtain ⟨R,hR,hK⟩ := bound_char_coordinate j K
  let C := ‖L‖ * Real.exp ((B+5)*R) * Real.exp (t*(k^2+B^2)+B*|y j|)
  refine ⟨fun ξ => C * gauss (t/2) ξ, (gauss_integrable (half_pos ht)).const_mul C, ?_⟩
  intro ξ z hz
  have hi := (Complex.abs_im_le_norm z).trans hz
  have hsq : z.re^2 + z.im^2 ≤ B^2 := by
    simpa only [Complex.sq_norm, Complex.normSq_apply, ← sq] using
      pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hy : z.im * y j ≤ B * |y j| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
  dsimp only [C, gauss]
  rw [D.shift_norm, mul_assoc (_ * _) _ _, ← Real.exp_add]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · apply (D.bound hK ξ z).trans
    gcongr
  · rw [Real.exp_le_exp]
    have h : k^2 - dot ξ ξ - 2 * ξ j * z.re - z.re^2 + z.im^2 ≤
        k^2+B^2 - dot ξ ξ/2 := by
      nlinarith [coord_le_dot ξ j, sq_nonneg (ξ j + 2*z.re)]
    nlinarith [mul_le_mul_of_nonneg_left h ht.le]

theorem Division.shift_integrable (D : Division L k j) {t : ℝ} (ht : 0 < t)
    (y : Point n) (z : ℂ) : Integrable (D.integrand t (embed y) z) := by
  obtain ⟨_,hg,hb⟩ := D.shift_integrable_bound ht y ‖z‖
  exact hg.mono' (D.meas _ _ _).aestronglyMeasurable
    (Eventually.of_forall fun ξ => hb ξ z le_rfl)

theorem Division.shift_entire (D : Division L k j) {t : ℝ} (ht : 0 < t)
    (y : Point n) :
    Differentiable ℂ (fun z => ∫ ξ, D.integrand t (embed y) z ξ) := by
  intro z
  obtain ⟨_,hg,hb⟩ := D.shift_integrable_bound ht y (1 + ‖z‖)
  refine diff_integral (D.meas t (embed y)) ?_ (by norm_num : (0 : ℝ) < 1) hg ?_
  · intro ξ
    have hq := D.entire ξ
    unfold integrand symbol pairing shift
    fun_prop
  · exact Eventually.of_forall fun ξ w hw => hb ξ w
      ((norm_le_norm_sub_add w z).trans (add_le_add_left
        (by simpa [dist_eq_norm] using (mem_ball.mp hw).le) _))

theorem Division.translate_integral (D : Division L k j) {t : ℝ} (ht : 0 < t)
    (y : Point n) (z : ℂ) :
    (∫ ξ, D.integrand t (embed y) z ξ) = D.heat t (embed y) := by
  apply sub_eq_zero.mp
  apply entire_zero_of_real
    (f := fun w => (∫ ξ, D.integrand t (embed y) w ξ) - D.heat t (embed y))
    ((D.shift_entire ht y).sub (differentiable_const _))
  intro r
  rw [sub_eq_zero, heat, ← integral_add_right_eq_self (D.integrand t (embed y) 0)
    (r • unitAxis j)]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [integrand, integrand, D.translate, shift_ofReal, shift_zero]


/-- The regularized inverse transform vanishes in the limit in a full
half-space. The contour shift uses real translation and the identity theorem. -/
theorem Division.far_limit (D : Division L k j) {R : ℝ}
    (hKR : ∀ x : K, |x.val j| ≤ R) {y : Point n} (hy : R+1 < y j) :
    Tendsto (fun t : ℝ => D.heat t (embed y)) (𝓝[>] 0) (𝓝 0) := by
  let c := y j - (R+1)
  have hc : 0 < c := sub_pos.mpr hy
  have h0 : Tendsto (fun t : ℝ => ‖L‖ * Real.exp (5*R + t*k^2) *
      (mass n t * Real.exp (-c/t))) (𝓝[>] 0) (𝓝 0) := by
    have a : Continuous (fun t : ℝ => ‖L‖ * Real.exp (5*R + t*k^2)) := by fun_prop
    simpa using (a.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul (mass_decay n hc)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  let z := -((t⁻¹ : ℝ) : ℂ) * I
  have hz : |z.im| = t⁻¹ := by simp [z, abs_of_pos ht0]
  let C := ‖L‖ * Real.exp (5*R+t*k^2) * Real.exp (-c/t)
  have hi := (gauss_integrable (n := n) ht0).const_mul C
  rw [sub_zero, ← D.translate_integral ht0 y z]
  calc
    _ ≤ ∫ ξ : Point n, C * gauss t ξ := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards with ξ
      rw [D.shift_norm]
      apply (mul_le_mul_of_nonneg_right (D.bound hKR ξ z) (Real.exp_pos _).le).trans
      apply le_of_eq
      dsimp only [C,gauss]
      rw [hz]
      simp only [show z.re = 0 by simp [z], show z.im = -t⁻¹ by simp [z],
        mul_assoc, ← Real.exp_add]
      congr 2
      dsimp only [c]
      field_simp
      ring
    _ = _ := by
      rw [integral_const_mul, gauss_integral ht0]
      unfold C
      ring

theorem Division.real_bound (D : Division L k j) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ, ‖D.q ξ 0‖ ≤ M := by
  obtain ⟨R,_,hK⟩ := bound_char_coordinate j K
  exact ⟨_,mul_nonneg (norm_nonneg _) (Real.exp_pos _).le, fun ξ => D.bound hK ξ 0⟩


def line (y v : Point n) (z : ℂ) : Freq n := embed y + z • embed v

@[simp] theorem line_real (y v : Point n) (s : ℝ) :
    line y v (s : ℂ) = embed (y + s • v) := by
  ext1 i
  simp [line, embed]

theorem pair_line (ξ y v : Point n) (z : ℂ) :
    pairing (embed ξ) (line y v z) = (dot ξ y : ℂ) + z * dot ξ v := by
  rw [pair_comm, line, pair_add, pair_smul, pair_embed, pair_embed,
    dot_comm y, dot_comm v]

theorem dot_sum (a : ℝ) (x y : Point n) :
    dot (x + a • y) (x + a • y) = dot x x + 2 * a * dot x y + a^2 * dot y y := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Division.lineNorm (D : Division L k j) (y v : Point n) (z : ℂ)
    (ξ : Point n) : ‖D.integrand 1 (line y v z) 0 ξ‖ =
      ‖D.q ξ 0‖ * Real.exp (k^2 - dot ξ ξ + z.im * dot ξ v) := by
  rw [integrand, norm_mul, Complex.norm_exp, shift_zero, pair_line, symbol, pair_embed]
  simp [Complex.mul_re, Complex.mul_im, sq]

theorem Division.heat_line (D : Division L k j) (y v : Point n) :
    Differentiable ℂ (fun z => D.heat 1 (line y v z)) := by
  obtain ⟨M,hM,hq⟩ := D.real_bound
  intro z
  let B := 1 + ‖z‖
  let C := M * Real.exp (k^2 + B^2 * dot v v/2)
  have hg := (gauss_integrable (n := n) (show 0 < (1:ℝ)/2 by norm_num)).const_mul C
  apply diff_integral (F := fun w => D.integrand 1 (line y v w) 0)
    (fun w => D.meas _ _ _) _ one_pos hg
  · filter_upwards with ξ
    intro w hw
    have hi : |w.im| ≤ B := (Complex.abs_im_le_norm w).trans
      ((norm_le_norm_sub_add w z).trans (add_le_add_left
        (by simpa [dist_eq_norm] using (mem_ball.mp hw).le) _))
    have hsq : w.im ^ 2 ≤ B^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
    have h := dot_nonneg (ξ + (-w.im) • v)
    rw [dot_sum] at h
    dsimp only [C, gauss]
    rw [D.lineNorm, mul_assoc M, ← Real.exp_add]
    apply mul_le_mul (hq ξ) _ (Real.exp_pos _).le hM
    rw [Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hsq (dot_nonneg v)]
  · intro ξ
    unfold integrand line pairing
    fun_prop

theorem Division.heat_continuous (D : Division L k j) {t : ℝ} (ht : 0 < t) :
    Continuous (fun y : Point n => D.heat t (embed y)) := by
  obtain ⟨M,_,hq⟩ := D.real_bound
  refine continuous_of_dominated (F := fun y : Point n => D.integrand t (embed y) 0)
    (fun y => (D.meas _ _ _).aestronglyMeasurable) ?_
    ((gauss_integrable ht).const_mul (M * Real.exp (t*k^2))) ?_
  · intro y
    filter_upwards with ξ
    rw [D.shift_norm]
    dsimp only [gauss]
    rw [mul_assoc M, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_right (hq ξ) _ |>.trans
    · apply le_of_eq
      simp [mul_add, sub_eq_add_neg]
    · positivity
  · filter_upwards with ξ
    unfold integrand pairing embed
    fun_prop

end Runge
end Passive
end
