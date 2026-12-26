import Passive.Heat

/-! Gaussian representation of increments of the regularized inverse. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
namespace Passive
namespace Runge
variable {n : ℕ} {K : Set (Point n)} [CompactSpace K] {k : ℝ}
open Complex (I)

variable {L : Functional K} {j : Fin n}

def kernel (K : Set (Point n)) [CompactSpace K] (k t : ℝ) (Y : Freq n) : C(K, ℂ) :=
  (mass n t : ℂ) • NormedSpace.exp
    (((t : ℂ) * (k : ℂ)^2) • (1 : C(K, ℂ)) -
      (1/(4*(t : ℂ))) • ∑ i, (coord K i - Y i • (1 : C(K,ℂ)))^2)

theorem kernel_apply (k t : ℝ) (Y : Freq n) (x : K) :
    kernel K k t Y x = (mass n t : ℂ) *
      Complex.exp (t * (k : ℂ)^2 - (∑ i, ((x.val i : ℂ) - Y i)^2) / (4*(t : ℂ))) := by
  have aux (f : C(K,ℂ)) : NormedSpace.exp f x = Complex.exp (f x) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
      (ContinuousMap.evalCLM ℂ (M := ℂ) x).continuous f
  rw [kernel, ContinuousMap.smul_apply, aux]
  simp [coord, div_eq_mul_inv, mul_comm]

theorem kernel_real (k t : ℝ) (y : Point n) (x : K) :
    kernel K k t (embed y) x =
      ((mass n t * Real.exp (t*k^2 - dot (x.val-y) (x.val-y) / (4*t)) : ℝ) : ℂ) := by
  rw [kernel_apply]
  simp [dot, embed, sq, Complex.ofReal_exp]

theorem exp_diff (K : Set (Point n)) [CompactSpace K] :
    Differentiable ℂ (NormedSpace.exp : C(K,ℂ) → C(K,ℂ)) :=
  fun _ => hasFDerivAt_exp.differentiableAt

theorem kernel_line (L : Functional K) (k t : ℝ) (y v : Point n) :
    Differentiable ℂ (fun z => L (kernel K k t (line y v z))) := by
  have h := exp_diff K
  unfold kernel line
  fun_prop

theorem kernel_meas (L : Functional K) (k : ℝ) (Y : Freq n) :
    Measurable (fun t => L (kernel K k t Y)) := by
  have h := (exp_diff K).continuous
  have hm : Measurable (mass n) := by
    unfold mass
    fun_prop
  let G (x : ℝ × ℝ × ℂ) := L ((x.1 : ℂ) • NormedSpace.exp
    (((x.2.1 : ℂ) * (k : ℂ)^2) • (1 : C(K, ℂ)) -
      x.2.2 • ∑ i, (coord K i - Y i • (1 : C(K,ℂ)))^2))
  have hg : Continuous G := by unfold G; fun_prop
  exact hg.measurable.comp (show Measurable
    (fun t : ℝ => (mass n t,t,1/(4*(t:ℂ)))) by fun_prop)

theorem kernel_continuous (K : Set (Point n)) [CompactSpace K] (k t : ℝ) :
    Continuous (fun y : Point n => kernel K k t (embed y)) := by
  have h := (exp_diff K).continuous
  unfold kernel embed
  fun_prop


def phase (k t : ℝ) (y ξ : Point n) : ℂ :=
  Complex.exp (t * symbol k (embed ξ) - I * pairing (embed ξ) (embed y))

theorem phase_norm (k t : ℝ) (y ξ : Point n) :
    ‖phase k t y ξ‖ = Real.exp (t*k^2) * gauss t ξ := by
  rw [phase, symbol, pair_embed, pair_embed, Complex.norm_exp, gauss, ← Real.exp_add]
  simp [Complex.mul_re, sq, mul_add, sub_eq_add_neg]

theorem phase_continuous (k : ℝ) :
    Continuous (fun p : ℝ × Point n × Point n => phase k p.1 p.2.1 p.2.2) := by
  unfold phase symbol embed pairing
  fun_prop

theorem phase_integrable (k : ℝ) {t : ℝ} (ht : 0 < t) (y : Point n) :
    Integrable (phase k t y) := by
  refine ((gauss_integrable ht).const_mul (Real.exp (t*k^2))).mono' ?_
    (Eventually.of_forall fun ξ => (phase_norm k t y ξ).le)
  exact ((phase_continuous k).comp
    (show Continuous (fun ξ : Point n => (t,y,ξ)) by fun_prop)).aestronglyMeasurable

theorem phase_char_integrable (K : Set (Point n)) [CompactSpace K]
    (k : ℝ) {t : ℝ} (ht : 0 < t) (y : Point n) :
    Integrable (fun ξ => phase k t y ξ • charFun K (embed ξ)) := by
  have hc : Continuous (fun ξ => charFun K (embed ξ)) :=
    (charFun_diff K).continuous.comp (by unfold embed; fun_prop)
  have hξ : Continuous (phase k t y) := (phase_continuous k).comp
    (show Continuous (fun ξ : Point n => (t,y,ξ)) by fun_prop)
  refine (phase_integrable k ht y).norm.mono' (hξ.smul hc).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((ContinuousMap.norm_le _ zero_le_one).mpr fun x => (norm_charFun_real ξ x).le)

theorem phase_char (k t : ℝ) (y ξ : Point n) (x : K) :
    (phase k t y ξ • charFun K (embed ξ)) x =
      Complex.exp (t * (k : ℂ)^2) * Complex.exp
        (-(t : ℂ) * ∑ i, (ξ i : ℂ)^2 +
          ∑ i, (I * ((x.val i : ℂ) - y i)) * ξ i) := by
  rw [ContinuousMap.smul_apply, smul_eq_mul, charFun_apply, phase, symbol,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold pairing embed
  have hsum : (∑ i, (I * ((x.val i : ℂ) - y i)) * ξ i) =
      I * (∑ i, (ξ i : ℂ) * x.val i) - I * (∑ i, (ξ i : ℂ) * y i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  simp only [sq]
  ring

theorem kernel_fourier (K : Set (Point n)) [CompactSpace K] (k : ℝ)
    {t : ℝ} (ht : 0 < t) (y : Point n) :
    ∫ ξ, phase k t y ξ • charFun K (embed ξ) = kernel K k t (embed y) := by
  ext1 x
  rw [ContinuousMap.integral_apply (phase_char_integrable K k ht y), kernel_apply]
  simp_rw [phase_char]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sum_add
    (b := (t : ℂ)) (by simpa using ht)]
  simp only [mass, Complex.ofReal_cpow (div_pos Real.pi_pos ht).le, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, Fintype.card_fin, mul_pow, Complex.I_sq,
    neg_one_mul, Finset.sum_neg_distrib, embed, neg_div, sub_eq_add_neg, Complex.exp_add]
  ring

theorem transform_fourier (L : Functional K) (k : ℝ)
    {t : ℝ} (ht : 0 < t) (y : Point n) :
    (∫ ξ, phase k t y ξ * transform L (embed ξ)) = L (kernel K k t (embed y)) := by
  rw [← kernel_fourier K k ht y, ← L.integral_comp_comm (phase_char_integrable K k ht y)]
  simp [transform]


theorem phase_deriv (k : ℝ) (y ξ : Point n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => phase k s y ξ)
      (phase k t y ξ * symbol k (embed ξ)) t := by
  have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := t))
  simpa [phase] using ((hc.mul_const (symbol k (embed ξ))).sub_const
    (I * pairing (embed ξ) (embed y))).cexp

theorem Division.int_freq (D : Division L k j) (y ξ : Point n)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Ioc a b, phase k t y ξ * transform L (embed ξ)) =
    D.integrand b (embed y) 0 ξ - D.integrand a (embed y) 0 ξ := by
  rw [← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => D.integrand t (embed y) 0 ξ)
  · intro t _
    have he := D.divides ξ 0
    rw [shift_zero] at he
    have h := (phase_deriv k y ξ t).const_mul (D.q ξ 0)
    rw [show D.q ξ 0 * (phase k t y ξ * symbol k (embed ξ)) =
      phase k t y ξ * transform L (embed ξ) by rw [← he]; ring] at h
    simpa only [integrand, phase, shift_zero] using h
  · exact ((show Continuous (fun t : ℝ => phase k t y ξ) from
      (phase_continuous k).comp (show Continuous (fun t : ℝ => (t,y,ξ)) by fun_prop)).mul continuous_const).intervalIntegrable _ _

theorem transform_bound (L : Functional K) (ξ : Point n) :
    ‖transform L (embed ξ)‖ ≤ ‖L‖ := by
  apply (L.le_opNorm _).trans
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((ContinuousMap.norm_le _ zero_le_one).mpr fun x => (norm_charFun_real ξ x).le)

theorem phase_prod_integrable (L : Functional K) (k : ℝ) (y : Point n)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (Function.uncurry fun ξ t => phase k t y ξ * transform L (embed ξ))
      (volume.prod (volume.restrict (Ioc a b))) := by
  have hi := (gauss_integrable (n := n) ha).mul_prod
    (integrable_const (μ := volume.restrict (Ioc a b)) (Real.exp (b*k^2) * ‖L‖))
  apply hi.mono'
  · have h : Continuous (fun ξ => transform L (embed ξ)) :=
      (transform_diff L).continuous.comp (by unfold embed; fun_prop)
    exact (((phase_continuous k).comp
      (show Continuous (fun p : Point n × ℝ => (p.2,y,p.1)) by fun_prop)).mul
        (h.comp continuous_fst)).aestronglyMeasurable
  · filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Point n)))).ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioc)] with p hp
    change p.2 ∈ Ioc a b at hp
    simp only [Function.uncurry, norm_mul, phase_norm]
    rw [← mul_assoc, mul_comm (gauss a _)]
    exact mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hp.2 (sq_nonneg _)))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hp.1.le)
          (dot_nonneg _))) (gauss_pos _ _).le (Real.exp_pos _).le)
      (transform_bound _ _) (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (gauss_pos _ _).le)

theorem Division.heat_diff (D : Division L k j) (y : Point n)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    D.heat b (embed y) - D.heat a (embed y) =
      ∫ t in Ioc a b, L (kernel K k t (embed y)) := by
  rw [heat, heat, ← integral_sub (D.shift_integrable (ha.trans_le hab) y 0)
    (D.shift_integrable ha y 0)]
  simp_rw [← D.int_freq y _ hab]
  rw [integral_integral_swap (phase_prod_integrable L k y ha b)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact transform_fourier L k (ha.trans ht.1) y

end Runge
end Passive
end
