import Passive.Energy

/-! A compactly supported current and its pointwise divergence estimate.
Free only requires smoothness at points where the field is nonzero. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n m : ℕ} {k : ℝ} {d : Point n} {K : Set (Point n)}

variable {t C : ℝ}

open scoped ComplexConjugate
open Complex (normSq)
open Energy

structure Free (k : ℝ) (u : Point n → ℂ) : Prop where
  continuous : Continuous u
  regular : ∀ x, u x ≠ 0 → ContDiffAt ℝ 2 u x
  pde : ∀ x, u x ≠ 0 → HelmholtzOperator k u x = 0

def grad (i : Fin n) (p : Point n → ℝ) (x : Point n) : ℝ :=
  fderiv ℝ p x (Runge.unitAxis i)

def current (p : Point n → ℝ) (u : Point n → ℂ) (x : Point n) : ℝ :=
  ∑ i, 2*p x * grad i p x * flux (u x) (directionalDerivative i u x)

def weight (k : ℝ) (p : Point n → ℝ) (u : Point n → ℂ) (x : Point n) : ℝ :=
  ((∑ i, 2 * grad i p x ^ 2) + p x^2 * k^2) * normSq (u x)

def vector (A σ t : ℝ) (p : Point n → ℝ) (u : Point n → ℂ) (i : Fin n) (x : Point n) : ℝ :=
  term A σ t (p x) (u x) (directionalDerivative i u x)

variable {u : Point n → ℂ} {p : Point n → ℝ} {x : Point n} {A σ : ℝ}

lemma grad_c1 (hp : ContDiffAt ℝ 2 p x) (i : Fin n) : ContDiffAt ℝ 1 (grad i p) x :=
  (hp.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

lemma dir_c1 (hu : ContDiffAt ℝ 2 u x) (i : Fin n) :
    ContDiffAt ℝ 1 (directionalDerivative i u) x :=
  (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

lemma vector_at (ht : 0 < t) (hp : ContDiffAt ℝ 2 p x) (hu : ContDiffAt ℝ 2 u x)
    (A σ : ℝ) (i : Fin n) : ContDiffAt ℝ 1 (vector A σ t p u i) x := by
  have hr := hu.of_le (by norm_num : 1 ≤ (2 : ℕ∞ω))
  have hw := hp.of_le (by norm_num : 1 ≤ (2 : ℕ∞ω))
  have hg : ContDiffAt ℝ 1 (fun y => shield t (normSq (u y))) x := by
    simp only [Complex.normSq_eq_norm_sq]
    exact (shield_c1 ht).contDiffAt.comp x (hr.norm_sq ℝ)
  have h : ContDiffAt ℝ 1 (fun y => conj (u y) * directionalDerivative i u y) x :=
    (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp x hr).mul (dir_c1 hu i)
  have hQ : ContDiffAt ℝ 1 (fun y => realPart (u y) (directionalDerivative i u y)) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x h
  have hJ : ContDiffAt ℝ 1 (fun y => flux (u y) (directionalDerivative i u y)) x :=
    Complex.imCLM.contDiff.contDiffAt.comp x h
  exact ((hw.pow 2).mul hg).mul ((contDiffAt_const.mul hQ).add
    ((contDiffAt_const.mul hg).mul hJ))

lemma near_zero (ht : 0 < t) (hu : Continuous u) (hz : u x = 0)
    (p : Point n → ℝ) (A σ : ℝ) (i : Fin n) :
    vector A σ t p u i =ᶠ[𝓝 x] (fun _ => 0) := by
  have he := (Complex.continuous_normSq.comp hu).tendsto x
  simp only [Function.comp_apply,hz,Complex.normSq_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (Real.exp_pos (-1/t)))] with y hy
  simp [vector,term,shield_zero ht (le_of_lt hy : normSq (u y) ≤ Real.exp (-1/t))]

lemma vector_c1 (ht : 0 < t) (hp : ContDiff ℝ 2 p) (hu : Free k u)
    (A σ : ℝ) (i : Fin n) : ContDiff ℝ 1 (vector A σ t p u i) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : u x = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (near_zero ht hu.continuous hx p A σ i)
  exact vector_at ht hp.contDiffAt (hu.regular _ hx) A σ i

lemma vector_deriv (ht : 0 < t) (hp : ContDiffAt ℝ 2 p x) (hu : ContDiffAt ℝ 2 u x)
    (A σ : ℝ) (i : Fin n) :
    grad i (vector A σ t p u i) x =
      rate A σ t (p x) (grad i p x) (u x) (directionalDerivative i u x)
        (secondDirectionalDerivative i u x) := by
  let l (r : ℝ) := x + r • Runge.unitAxis i
  have hl : l 0 = x := by simp [l]
  have hh : HasDerivAt (fun r => u (l r)) (directionalDerivative i u (l 0)) 0 := by
    rw [hl]
    exact along (hu.differentiableAt (by norm_num)) (Runge.unitAxis i)
  have hv : HasDerivAt (fun r => directionalDerivative i u (l r))
      (secondDirectionalDerivative i u x) 0 :=
    along ((dir_c1 hu i).differentiableAt one_ne_zero) (Runge.unitAxis i)
  have hw : HasDerivAt (fun r => p (l r)) (grad i p x) 0 :=
    along (hp.differentiableAt (by norm_num)) (Runge.unitAxis i)
  have hd := term_deriv hh hv hw ht A σ
  simp only [hl] at hd
  exact (along ((vector_at ht hp hu A σ i).differentiableAt one_ne_zero)
    (Runge.unitAxis i)).unique hd

lemma sum_pde (he : HelmholtzOperator k u x = 0) :
    (∑ i, realPart (u x) (secondDirectionalDerivative i u x)) = -k^2 * normSq (u x) ∧
    (∑ i, flux (u x) (secondDirectionalDerivative i u x)) = 0 := by
  have hs : (∑ i, conj (u x) * secondDirectionalDerivative i u x) =
      ((-k^2 * normSq (u x) : ℝ):ℂ) := by
    rw [← Finset.mul_sum]
    change conj (u x) * laplacian u x = _
    have hl := eq_neg_of_add_eq_zero_left he
    rw [show laplacian u x = -((k:ℂ)^2 * u x) from hl]
    push_cast
    rw [← Complex.mul_conj]
    ring
  constructor
  · simpa only [Energy.realPart,Complex.re_sum,Complex.ofReal_re] using congrArg Complex.re hs
  · simpa only [flux,Complex.im_sum,Complex.ofReal_im] using congrArg Complex.im hs

def divergence (V : Fin n → Point n → ℝ) (x : Point n) := ∑ i, grad i (V i) x

lemma divergence_lower (ht : 0 < t) (hc : 0 < C) (hC : ∀ y, deriv Real.smoothTransition y ≤ C)
    (hσ : σ = 1 ∨ σ = -1) (hp : ContDiff ℝ 2 p) (hu : Free k u) (x : Point n) :
    σ * (shield t (normSq (u x)))^2 * current p u x -
      (4*C*t) * shield t (normSq (u x)) * weight k p u x ≤
    divergence (vector (4*C*t) σ t p u) x := by
  by_cases hx : u x = 0
  · have he (i : Fin n) : grad i (vector (4*C*t) σ t p u i) x = 0 := by
      rw [grad,(near_zero ht hu.continuous hx p (4*C*t) σ i).fderiv (𝕜 := ℝ) |>.eq_of_nhds]
      simp
    simp [divergence,he,hx,weight,shield]
  obtain ⟨h₁,h₂⟩ := sum_pde (hu.pde x hx)
  let a := 4*C*t
  let g := shield t (normSq (u x))
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      -(2*a*g*grad i p x^2*normSq (u x)) +
      σ*g^2*(2*p x*grad i p x*flux (u x) (directionalDerivative i u x)) +
      p x^2*g*(a*realPart (u x) (secondDirectionalDerivative i u x) +
        σ*g*flux (u x) (secondDirectionalDerivative i u x)) ≤
        grad i (vector a σ t p u i) x := by
    rw [vector_deriv ht hp.contDiffAt (hu.regular _ hx)]
    exact term_lower ht hc hC hσ _ _ _ _ _
  refine le_of_eq_of_le ?_ (Finset.sum_le_sum hi)
  simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,h₁,h₂,current,weight]
  unfold a g
  ring

end Conservation
end Passive
end
