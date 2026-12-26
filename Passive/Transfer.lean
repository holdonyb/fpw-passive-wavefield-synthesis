import Passive.Support
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Compact support and Fourier integration by parts for classical fields. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
namespace Passive
namespace Runge
variable {n : ℕ} {K : Set (Point n)} [CompactSpace K] {k : ℝ}
open Complex (I)

variable {f : Point n → ℂ} {L : Functional K} {j : Fin n}

theorem direction_compact (hf : HasCompactSupport f) (i : Fin n) :
    HasCompactSupport (directionalDerivative i f) :=
  (hf.fderiv ℝ).comp_left (g := fun A : Point n →L[ℝ] ℂ => A (Pi.single i 1)) rfl

theorem direction_smooth {m : WithTop ℕ∞} (hf : ContDiff ℝ (m+1) f) (i : Fin n) :
    ContDiff ℝ m (directionalDerivative i f) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

theorem direction_cont (hf : ContDiff ℝ 1 f) (i : Fin n) :
    Continuous (directionalDerivative i f) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem direction_one (hf : ContDiff ℝ 2 f) (i : Fin n) :
    ContDiff ℝ 1 (directionalDerivative i f) :=
  direction_smooth (m := 1) (hf.of_le (by norm_num)) i

theorem second_cont (hf : ContDiff ℝ 2 f) (i : Fin n) :
    Continuous (secondDirectionalDerivative i f) :=
  direction_cont (direction_one hf i) i

theorem second_compact (hf : HasCompactSupport f) (i : Fin n) :
    HasCompactSupport (secondDirectionalDerivative i f) :=
  direction_compact (direction_compact hf i) i

theorem laplacian_cont (hf : ContDiff ℝ 2 f) :
    Continuous (laplacian f) :=
  continuous_finsetSum _ (fun i _ => second_cont hf i)

theorem laplacian_compact (hf : HasCompactSupport f) :
    HasCompactSupport (laplacian f) := by
  suffices h : ∀ s : Finset (Fin n), HasCompactSupport
      (fun x => ∑ i ∈ s, secondDirectionalDerivative i f x) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using! (HasCompactSupport.zero : HasCompactSupport (0 : Point n → ℂ))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (second_compact hf i).add ih

theorem operator_cont (k : ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (HelmholtzOperator k f) :=
  (laplacian_cont hf).add (continuous_const.mul hf.continuous)

theorem operator_compact (k : ℝ) (hf : HasCompactSupport f) :
    HasCompactSupport (HelmholtzOperator k f) :=
  (laplacian_compact hf).add (hf.mul_left (f := fun _ => (k : ℂ)^2))

theorem ibp (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin n)
    (ξ : Point n) :
    (∫ x, directionalDerivative i f x * planeWave (-1) ξ x) =
      (I * ξ i) * ∫ x, f x * planeWave (-1) ξ x := by
  have hw := planeWave_contDiff (-1) ξ
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := f) (g := planeWave (-1) ξ) (μ := volume) (v := Pi.single i 1)
    (((direction_cont hf i).mul hw.continuous).integrable_of_hasCompactSupport
      (direction_compact hc i).mul_right)
    ((hf.continuous.mul (direction_cont (hw.of_le (by norm_num)) i)).integrable_of_hasCompactSupport
      hc.mul_right)
    ((hf.continuous.mul hw.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hf.differentiable (by norm_num) x)
    (fun x _ => hw.differentiable (by norm_num) x)
  change (∫ x, f x * directionalDerivative i (planeWave (-1) ξ) x) =
    -(∫ x, directionalDerivative i f x * planeWave (-1) ξ x) at h
  rw [← neg_neg (∫ x, directionalDerivative i f x * planeWave (-1) ξ x), ← h,
    ← integral_neg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [directionalDerivative_planeWave]
  push_cast
  ring


theorem ibp₂ (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (i : Fin n)
    (ξ : Point n) :
    (∫ x, secondDirectionalDerivative i f x * planeWave (-1) ξ x) =
      -((ξ i : ℂ)^2) * ∫ x, f x * planeWave (-1) ξ x := by
  rw [secondDirectionalDerivative, ibp (direction_one hf i) (direction_compact hc i),
    ibp (hf.of_le (by norm_num)) hc]
  generalize (∫ x, f x * planeWave (-1) ξ x) = z
  linear_combination (ξ i : ℂ)^2 * z * Complex.I_sq

theorem ibp_operator (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (k : ℝ)
    (ξ : Point n) :
    (∫ x, HelmholtzOperator k f x * planeWave (-1) ξ x) =
      symbol k (embed ξ) * ∫ x, f x * planeWave (-1) ξ x := by
  have hw := (planeWave_contDiff (-1) ξ).continuous
  have hi := ((laplacian_cont hf).mul hw).integrable_of_hasCompactSupport
    (μ := volume) (laplacian_compact hc).mul_right
  have h' := (((continuous_const (y := (k : ℂ)^2)).mul hf.continuous).mul hw)
    |>.integrable_of_hasCompactSupport (μ := volume)
      ((hc.mul_left (f := fun _ => (k : ℂ)^2)).mul_right (f' := planeWave (-1) ξ))
  simp only [HelmholtzOperator, add_mul]
  rw [integral_add (f := fun x => laplacian f x * planeWave (-1) ξ x)
    (g := fun x => (k:ℂ)^2 * f x * planeWave (-1) ξ x) hi h']
  simp only [laplacian, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum (f := fun i x => secondDirectionalDerivative i f x * planeWave (-1) ξ x)
    _ (fun i _ => ((second_cont hf i).mul hw).integrable_of_hasCompactSupport
    (second_compact hc i).mul_right)]
  simp_rw [ibp₂ hf hc, integral_const_mul]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, symbol]
  simp only [pairing, embed, ← sq]
  ring


theorem phase_eq (k t : ℝ) (y ξ : Point n) :
    phase k t y ξ = Complex.exp (t * symbol k (embed ξ)) * planeWave (-1) ξ y := by
  rw [phase, pair_embed, planeWave, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem fourier_swap (hf : Continuous f) (hc : HasCompactSupport f)
    (k : ℝ) {t : ℝ} (ht : 0 < t) {g : Point n → ℂ} (hg : Measurable g)
    {M : ℝ} (hb : ∀ ξ, ‖g ξ‖ ≤ M) :
    (∫ y, f y * ∫ ξ, g ξ * phase k t y ξ) =
      ∫ ξ, (g ξ * Complex.exp (t * symbol k (embed ξ))) *
        ∫ y, f y * planeWave (-1) ξ y := by
  have hi : Integrable (Function.uncurry fun y ξ => f y * (g ξ * phase k t y ξ))
      (volume.prod volume) := by
    apply ((hf.integrable_of_hasCompactSupport hc).norm.mul_prod
      ((gauss_integrable ht).const_mul (M * Real.exp (t*k^2)))).mono'
    · have hp : Continuous (fun p : Point n × Point n => phase k t p.1 p.2) :=
        (phase_continuous k).comp (show Continuous (fun p : Point n × Point n =>
          (t,p.1,p.2)) by fun_prop)
      exact ((hf.measurable.comp measurable_fst).mul
        ((hg.comp measurable_snd).mul hp.measurable)).aestronglyMeasurable
    · filter_upwards with p
      simp only [Function.uncurry, norm_mul, phase_norm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)) (Real.exp_pos _).le)
          (gauss_pos _ _).le
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with ξ
  apply integral_congr_ae
  filter_upwards with y
  rw [phase_eq]
  ring

/-- Fourier integration by parts transfers the Helmholtz operator onto
a compactly supported classical extension, with no boundary regularity of K. -/
theorem Division.transfer (D : Division L k j) (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) {t : ℝ} (ht : 0 < t) :
    (∫ y, HelmholtzOperator k f y * D.heat t (embed y)) =
      L (∫ y, f y • kernel K k t (embed y)) := by
  have hi : Integrable (fun y => f y • kernel K k t (embed y)) :=
    (hf.continuous.smul (kernel_continuous K k t)).integrable_of_hasCompactSupport
      (hc.smul_right (f' := fun y => kernel K k t (embed y)))
  rw [← L.integral_comp_comm hi]
  have hker (y : Point n) :
      L (f y • kernel K k t (embed y)) =
        f y * ∫ ξ, transform L (embed ξ) * phase k t y ξ := by
    rw [map_smul, smul_eq_mul, ← transform_fourier L k ht]
    apply congrArg (f y * ·)
    exact integral_congr_ae (Eventually.of_forall fun ξ => mul_comm _ _)
  have he (y : Point n) :
      D.heat t (embed y) = ∫ ξ, D.q ξ 0 * phase k t y ξ := by
    simp only [heat, integrand, phase, shift_zero]
  obtain ⟨M,_,hm⟩ := D.real_bound
  have hmeas : Measurable (fun ξ => transform L (embed ξ)) :=
    ((transform_diff L).continuous.comp (show Continuous (embed (n := n)) by
      unfold embed; fun_prop)).measurable
  simp_rw [he,hker]
  rw [fourier_swap (operator_cont k hf) (operator_compact k hc) k ht (D.measurable 0) hm,
    fourier_swap hf.continuous hc k ht hmeas (transform_bound L)]
  apply integral_congr_ae
  filter_upwards with ξ
  have h := D.divides ξ 0
  rw [shift_zero] at h
  rw [ibp_operator hf hc, ← h]
  ring

end Runge
end Passive
end
