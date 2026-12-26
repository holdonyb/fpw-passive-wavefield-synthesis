import Passive.Current

/-! A weak zero-current identity without boundary regularity assumptions. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n m : ℕ} {k : ℝ} {d : Point n} {K : Set (Point n)}

open Complex (normSq)
variable {u : Point n → ℂ} {p : Point n → ℝ} {t σ : ℝ}

lemma grad_cont (hp : ContDiff ℝ 1 p) (i : Fin n) : Continuous (grad i p) :=
  (hp.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma grad_compact (hp : HasCompactSupport p) (i : Fin n) : HasCompactSupport (grad i p) :=
  (hp.fderiv ℝ).comp_left (g := fun L : Point n →L[ℝ] ℝ => L (Runge.unitAxis i)) rfl

lemma grad_zero (hp : ContDiff ℝ 1 p) (hc : HasCompactSupport p) (i : Fin n) :
    (∫ x, grad i p x) = 0 := by
  have hi : Integrable (grad i p) :=
    (grad_cont hp i).integrable_of_hasCompactSupport (grad_compact hc i)
  have hs : Integrable p := hp.continuous.integrable_of_hasCompactSupport hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : Point n => (1:ℝ)) (g := p) (μ := volume) (v := Runge.unitAxis i)
    (by simp) (by simp only [one_mul]; exact hi) (by simpa using hs)
    (fun y _ => differentiableAt_const _) (fun y _ => hp.differentiable one_ne_zero y)
  simpa [grad] using h

lemma divergence_integral {V : Fin n → Point n → ℝ}
    (hp : ∀ i, ContDiff ℝ 1 (V i)) (hc : ∀ i, HasCompactSupport (V i)) :
    Integrable (divergence V) ∧ (∫ x, divergence V x) = 0 := by
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (grad i (V i)) :=
    (grad_cont (hp i) i).integrable_of_hasCompactSupport (grad_compact (hc i) i)
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold divergence
  rw [integral_finsetSum _ hi]
  exact Finset.sum_eq_zero (fun i _ => grad_zero (hp i) (hc i) i)

lemma vector_compact (hc : HasCompactSupport p) (u : Point n → ℂ) (A σ t : ℝ) (i : Fin n) :
    HasCompactSupport (vector A σ t p u i) := by
  refine hc.mono ?_
  intro x hx hz
  exact hx (by simp [vector,Energy.term,hz])

lemma weight_nonneg (k : ℝ) (p : Point n → ℝ) (u : Point n → ℂ) (x : Point n) :
    0 ≤ weight k p u x :=
  mul_nonneg (by positivity) (Complex.normSq_nonneg _)

lemma weight_integrable (hp : ContDiff ℝ 2 p) (hc : HasCompactSupport p) (hu : Continuous u)
    (k : ℝ) : Integrable (weight k p u) := by
  have hg (i : Fin n) := grad_cont (hp.of_le (by norm_num)) i
  have hw : Continuous (weight k p u) :=
    ((continuous_finsetSum _ (fun i _ => continuous_const.mul ((hg i).pow 2))).add
      ((hp.continuous.pow 2).mul continuous_const)).mul (Complex.continuous_normSq.comp hu)
  apply hw.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro hc.isCompact
  intro x hx
  simp [weight,grad,image_eq_zero_of_notMem_tsupport hx,fderiv_of_notMem_tsupport ℝ hx]

def screened (p : Point n → ℝ) (u : Point n → ℂ) (t : ℝ) (x : Point n) : ℝ :=
  shield t (normSq (u x))^2 * current p u x

lemma screen_meas (ht : 0 < t) (hu : Continuous u) (hi : Integrable (current p u)) :
    AEStronglyMeasurable (screened p u t) volume :=
  (((shield_c1 ht).continuous.comp (Complex.continuous_normSq.comp hu)).pow 2).aestronglyMeasurable.mul
    hi.aestronglyMeasurable

lemma screen_bound (p : Point n → ℝ) (u : Point n → ℂ) (t : ℝ) (x : Point n) :
    ‖screened p u t x‖ ≤ ‖current p u x‖ := by
  have hs := shield_range t (normSq (u x))
  rw [screened,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.1 hs.2)

lemma screen_limit (hu : Continuous u) (hi : Integrable (current p u)) :
    Tendsto (fun t => ∫ x, screened p u t x) (𝓝[>] (0:ℝ)) (𝓝 (∫ x, current p u x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (F := screened p u)
    (fun x => ‖current p u x‖)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact screen_meas ht hu hi
  · exact Eventually.of_forall (fun t => ae_of_all _ (screen_bound p u t))
  · exact hi.norm
  · refine ae_of_all _ (fun x => ?_)
    by_cases hx : u x = 0
    · have hcur : current p u x = 0 := by simp [current,Energy.flux,hx]
      simpa only [screened,hcur,mul_zero] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (0:ℝ)))
    have ht := ((shield_limit (Complex.normSq_pos.mpr hx)).pow 2).mul_const (current p u x)
    simpa only [one_pow,one_mul,screened] using ht

lemma signed_current (hp : ContDiff ℝ 2 p) (hc : HasCompactSupport p) (hu : Free k u)
    (hi : Integrable (current p u)) (hσ : σ = 1 ∨ σ = -1) :
    σ * (∫ x, current p u x) ≤ 0 := by
  obtain ⟨C,hc',hC⟩ := transition_bound
  let W := ∫ x, weight k p u x
  have hw := weight_integrable hp hc hu.continuous k
  have ht : Tendsto (fun t => 4*C*t*W) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      (((tendsto_id (x := 𝓝 (0:ℝ))).const_mul (4*C)).mul_const W)
  refine le_of_tendsto_of_tendsto ((screen_limit hu.continuous hi).const_mul σ) ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hti : Integrable (screened p u t) :=
    hi.mono (screen_meas ht' hu.continuous hi) (ae_of_all _ (screen_bound p u t))
  obtain ⟨hV,h0⟩ := divergence_integral (vector_c1 ht' hp hu (4*C*t) σ)
    (vector_compact hc u _ _ _)
  have hm := integral_mono ((hti.const_mul σ).sub (hw.const_mul (4*C*t))) hV (by
    intro x
    refine le_trans ?_ (divergence_lower ht' hc' hC hσ hp hu x)
    change σ * screened p u t x - 4*C*t*weight k p u x ≤ _
    rw [screened,← mul_assoc]
    apply sub_le_sub_left
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (shield_range t _).2) (weight_nonneg _ _ _ _))
  simp only [Pi.sub_apply] at hm
  rw [h0,integral_sub (hti.const_mul σ) (hw.const_mul (4*C*t)),
    integral_const_mul,integral_const_mul] at hm
  exact sub_nonpos.mp hm

theorem current_zero (hp : ContDiff ℝ 2 p) (hc : HasCompactSupport p) (hu : Free k u)
    (hi : Integrable (current p u)) :
    (∫ x, current p u x) = 0 := by
  have h1 := signed_current hp hc hu hi (Or.inl (rfl : (1:ℝ) = 1))
  have h2 := signed_current hp hc hu hi (Or.inr (rfl : (-1:ℝ) = -1))
  linarith

end Conservation
end Passive
end
