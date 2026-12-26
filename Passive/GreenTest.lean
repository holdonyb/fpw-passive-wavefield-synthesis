import Passive.RelData

/-! Bilinear Green identity with compactly supported tests and translated radial cutoffs. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n m : ℕ} {k : ℝ} {d : Point n} {K : Set (Point n)}

open Energy Closure
variable {a b r : ℝ} {x y : Point n} {u v : Point n → ℂ} {c : Configuration n}

variable {p q : Point n → ℝ}

def joint (i : Fin n) (u v : Point n → ℂ) (x : Point n) : ℂ :=
  v x * directionalDerivative i u x - u x * directionalDerivative i v x

def pairing (p : Point n → ℝ) (u v : Point n → ℂ) (x : Point n) : ℂ :=
  ∑ i, (grad i p x : ℂ) * joint i u v x

def product (p : Point n → ℝ) (u v : Point n → ℂ) (i : Fin n) (x : Point n) : ℂ :=
  (p x : ℂ) * joint i u v x

lemma complex_grad_zero (hf : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (i : Fin n) :
    Integrable (directionalDerivative i u) ∧ (∫ x, directionalDerivative i u x) = 0 := by
  have hd : HasCompactSupport (directionalDerivative i u) :=
    (hc.fderiv ℝ).comp_left (g := fun L : Point n →L[ℝ] ℂ => L (Runge.unitAxis i)) rfl
  have hct : Continuous (directionalDerivative i u) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi := hct.integrable_of_hasCompactSupport (μ := volume) hd
  have hs := hf.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : Point n => (1:ℂ)) (g := u) (μ := volume) (v := Runge.unitAxis i)
    (by simp) (by simp only [one_mul]; exact hi) (by simpa using hs)
    (fun y _ => differentiableAt_const _) (fun y _ => hf.differentiable one_ne_zero y)
  exact ⟨hi, by simpa [directionalDerivative,Runge.unitAxis] using h⟩

lemma product_compact (hc : HasCompactSupport p) (u v : Point n → ℂ) (i : Fin n) :
    HasCompactSupport (product p u v i) := by
  refine hc.mono ?_
  intro x hx hz
  apply hx
  simp [product,hz]

lemma product_diff (hp : ContDiffAt ℝ 1 p x) (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) (i : Fin n) : ContDiffAt ℝ 1 (product p u v i) x :=
  (Complex.ofRealCLM.contDiff.contDiffAt.comp x hp).mul
    (((hv.of_le (by norm_num)).mul (dir_c1 hu i)).sub
     ((hu.of_le (by norm_num)).mul (dir_c1 hv i)))

lemma product_deriv (hp : ContDiffAt ℝ 1 p x) (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) (i : Fin n) :
    directionalDerivative i (product p u v i) x =
      (grad i p x : ℂ) * joint i u v x + p x *
        (v x * secondDirectionalDerivative i u x - u x * secondDirectionalDerivative i v x) := by
  let l (r : ℝ) := x + r • Runge.unitAxis i
  have hl : l 0 = x := by simp [l]
  have hw : HasDerivAt (fun r => p (l r)) (grad i p x) 0 :=
    along (hp.differentiableAt one_ne_zero) (Runge.unitAxis i)
  have hz : HasDerivAt (fun r => (p (l r) : ℂ)) (grad i p x : ℂ) 0 := hw.ofReal_comp
  have ha (f : Point n → ℂ) (hf : ContDiffAt ℝ 2 f x) :
      HasDerivAt (fun r => f (l r)) (directionalDerivative i f x) 0 :=
    along (hf.differentiableAt (by norm_num)) (Runge.unitAxis i)
  have hb (f : Point n → ℂ) (hf : ContDiffAt ℝ 2 f x) :
      HasDerivAt (fun r => directionalDerivative i f (l r))
        (secondDirectionalDerivative i f x) 0 :=
    along ((dir_c1 hf i).differentiableAt one_ne_zero) (Runge.unitAxis i)
  have hd := hz.mul (((ha v hv).mul (hb u hu)).sub ((ha u hu).mul (hb v hv)))
  have ht := (along ((product_diff hp hu hv i).differentiableAt one_ne_zero)
    (Runge.unitAxis i)).unique hd
  simp only [Pi.sub_apply,Pi.mul_apply,hl] at ht
  change fderiv ℝ (product p u v i) x (Runge.unitAxis i) = _
  rw [ht]
  unfold joint
  ring

lemma product_off (hx : x ∉ tsupport p) (u v : Point n → ℂ) (i : Fin n) :
    product p u v i =ᶠ[𝓝 x] 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
  simp [product,hz]

lemma green_identity (hp : ContDiff ℝ 1 p) (hc : HasCompactSupport p)
    (hu : ∀ x ∈ tsupport p, ContDiffAt ℝ 2 u x ∧ HelmholtzOperator k u x = 0)
    (hv : ∀ x ∈ tsupport p, ContDiffAt ℝ 2 v x ∧ HelmholtzOperator k v x = 0) :
    Integrable (pairing p u v) ∧ (∫ x, pairing p u v x) = 0 := by
  have hdiff (i : Fin n) : ContDiff ℝ 1 (product p u v i) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport p
    · exact product_diff hp.contDiffAt (hu z hz).1 (hv z hz).1 i
    · exact contDiffAt_const.congr_of_eventuallyEq (product_off hz u v i)
  have h (i : Fin n) := complex_grad_zero (hdiff i) (product_compact hc u v i) i
  have he : pairing p u v =
      fun z => ∑ i, directionalDerivative i (product p u v i) z := by
    ext1 z
    by_cases hz : z ∈ tsupport p
    · simp only [product_deriv hp.contDiffAt (hu z hz).1 (hv z hz).1,Finset.sum_add_distrib,
        ← Finset.mul_sum,Finset.sum_sub_distrib]
      change pairing p u v z = pairing p u v z + (p z : ℂ) *
        (v z * laplacian u z - u z * laplacian v z)
      have a1 : laplacian u z = - ((k:ℂ)^2 * u z) := eq_neg_of_add_eq_zero_left (hu z hz).2
      have a2 : laplacian v z = - ((k:ℂ)^2 * v z) := eq_neg_of_add_eq_zero_left (hv z hz).2
      rw [a1,a2]
      ring
    · apply Finset.sum_congr rfl
      intro i _
      rw [grad,directionalDerivative,(notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq,
        (product_off hz u v i).fderiv_eq]
      simp
  rw [he]
  have hi (i : Fin n) (_ : i ∈ Finset.univ) := (h i).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_eq_zero fun i _ => (h i).2

lemma pairing_sub (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q)
    (u v : Point n → ℂ) (x : Point n) :
    pairing (fun z => p z - q z) u v x = pairing p u v x - pairing q u v x := by
  rw [pairing,pairing,pairing,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [grad,fderiv_fun_sub (hp.differentiable one_ne_zero x) (hq.differentiable one_ne_zero x),
    sub_apply,Complex.ofReal_sub,sub_mul]

def square (a b : ℝ) (y x : Point n) : ℝ :=
  cutoff a b (x-y) * cutoff a b (x-y)

lemma square_c1 (a b : ℝ) (y : Point n) : ContDiff ℝ 1 (square a b y) := by
  have h : ContDiff ℝ 1 (fun x : Point n => cutoff a b (x-y)) :=
    ((cutoff_c2 n a b).of_le (by norm_num)).comp (contDiff_id.sub contDiff_const)
  exact h.mul h

lemma square_compact (ha : 0 < a) (hab : a < b) (y : Point n) :
    HasCompactSupport (square a b y) :=
  ((cutoff_compact ha hab n).comp_homeomorph (Homeomorph.subRight y)).mul_right

lemma square_grad (a b : ℝ) (x y : Point n) (i : Fin n) :
    grad i (square a b y) x = slope a b (x-y) * (x-y) i := by
  have hh := ((cutoff_c2 n a b).differentiable (by norm_num) (x-y)).hasFDerivAt
  have hd := hh.comp (f := fun z => z-y) x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)
  have he := (hd.mul hd).fderiv
  change fderiv ℝ (square a b y) x = _ at he
  rw [grad,he]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,smul_eq_mul,Function.comp_apply]
  have hg := gradient_cutoff a b (x-y) i
  unfold grad at hg
  rw [hg,slope]
  ring

def atFlux (a b : ℝ) (y : Point n) (u v : Point n → ℂ) (x : Point n) : ℂ :=
  (slope a b (x-y) : ℂ) * (v x * D (x-y) u x - u x * D (x-y) v x)

lemma expand_d (u : Point n → ℂ) (w x : Point n) :
    D w u x = ∑ i, (w i : ℂ) * directionalDerivative i u x := by
  unfold D
  conv_lhs => arg 2; rw [← unit_expansion w]
  rw [map_sum]
  simp only [map_smul,directionalDerivative,Runge.unitAxis,Complex.real_smul]

lemma square_flux (a b : ℝ) (x y : Point n) (u v : Point n → ℂ) :
    pairing (square a b y) u v x = atFlux a b y u v x := by
  rw [atFlux,expand_d,expand_d,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [square_grad,Complex.ofReal_mul,joint]
  ring

lemma zero_flux (a b : ℝ) (x : Point n) (u v : Point n → ℂ) :
    atFlux a b 0 u v x = pairFlux a b u v x := by
  simp only [atFlux,pairFlux,sub_zero]

end Conservation
end Passive
end
