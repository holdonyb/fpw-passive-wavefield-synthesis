import Passive.ExteriorCurrent
import Passive.Shell

/-! On any obstacle-free spherical shell, the radial current of a sound-soft
total field cannot have strict sign. Holes may contain obstacles. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n m : ℕ} {k : ℝ} {d : Point n} {K : Set (Point n)}

open Real (smoothTransition)
open Energy
variable {a b r : ℝ} {x : Point n} {u : Point n → ℂ} {c : Configuration n}

def profile (a b r : ℝ) := smoothTransition ((b^2-r)/(b^2-a^2))

def cutoff (a b : ℝ) (x : Point n) := profile a b (dot x x)

lemma profile_c2 (a b : ℝ) : ContDiff ℝ 2 (profile a b) := by
  have h : ContDiff ℝ 2 smoothTransition := Real.smoothTransition.contDiff
  exact h.comp ((contDiff_const.sub contDiff_id).div_const _)

lemma cutoff_c2 (n : ℕ) (a b : ℝ) : ContDiff ℝ 2 (cutoff a b : Point n → ℝ) := by
  have h : ContDiff ℝ 2 (fun y : Point n => dot y y) := by unfold dot; fun_prop
  exact (profile_c2 a b).comp h

lemma profile_inner (ha : 0 < a) (hab : a < b) (hr : r ≤ a^2) :
    profile a b r = 1 := by
  exact Real.smoothTransition.one_of_one_le ((one_le_div (by nlinarith : 0 < b^2-a^2)).mpr
    (by linarith))

lemma profile_outer (ha : 0 < a) (hab : a < b) (hr : b^2 ≤ r) :
    profile a b r = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (by nlinarith))

lemma cutoff_compact (ha : 0 < a) (hab : a < b) (n : ℕ) :
    HasCompactSupport (cutoff a b : Point n → ℝ) := by
  apply HasCompactSupport.intro (regcompact n b)
  intro x hx
  apply profile_outer ha hab
  rw [← euclidean_sq]
  exact pow_le_pow_left₀ (ha.trans hab).le (not_le.mp hx).le _

lemma cutoff_flat {Ω : Set (Point n)} (ha : 0 < a) (hab : a < b)
    (hs : Closure.shell n a b ⊆ Ω) :
    FlatOff (cutoff a b) Ω := by
  intro x hx
  have hh : euclidean x ∉ Icc a b := fun h => hx (hs h)
  rcases lt_or_ge (euclidean x) a with h|h
  · refine ⟨1,?_⟩
    filter_upwards [Physical.Layer.econt.continuousAt.eventually (gt_mem_nhds h)] with y hy
    apply profile_inner ha hab
    rw [← euclidean_sq]
    exact pow_le_pow_left₀ (enn y) (le_of_lt hy) _
  have ht : b < euclidean x := lt_of_not_ge (fun le => hh ⟨h,le⟩)
  refine ⟨0,?_⟩
  filter_upwards [Physical.Layer.econt.continuousAt.eventually (lt_mem_nhds ht)] with y hy
  apply profile_outer ha hab
  rw [← euclidean_sq]
  exact pow_le_pow_left₀ (ha.trans hab).le (le_of_lt hy) _

lemma profile_nonpos (ha : 0 < a) (hab : a < b) (r : ℝ) :
    deriv (profile a b) r ≤ 0 := by
  have h : Antitone (profile a b) := by
    intro s t hst
    exact Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) (by nlinarith))
  exact h.deriv_nonpos

lemma unit_expansion (x : Point n) : ∑ i, x i • Runge.unitAxis i = x := by
  ext j
  simp [Finset.sum_apply,Runge.unitAxis,Pi.single_apply]

lemma gradient_cutoff (a b : ℝ) (x : Point n) (i : Fin n) :
    grad i (cutoff a b) x = deriv (profile a b) (dot x x) * (2*x i) := by
  have he : HasFDerivAt (fun y : Point n => dot y y) (eform x + eform x) x := by
    unfold dot eform
    rw [← Finset.sum_add_distrib]
    exact HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_apply j x).fun_mul (hasFDerivAt_apply j x)
  have hp := ((profile_c2 a b).differentiable (by norm_num) (dot x x)).hasDerivAt
  have hf := hp.hasFDerivAt.comp (f := fun y : Point n => dot y y) x he
  change fderiv ℝ (profile a b ∘ fun y : Point n => dot y y) x (Runge.unitAxis i) = _
  rw [hf.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
    add_apply,eform_apply,Runge.dot_comm,Runge.dot_unitAxis,smul_eq_mul]
  ring

def radialFlux (u : Point n → ℂ) (x : Point n) : ℝ :=
  flux (u x) (fderiv ℝ u x x)

lemma radial_sum (u : Point n → ℂ) (x : Point n) :
    radialFlux u x = ∑ i, x i * flux (u x) (directionalDerivative i u x) := by
  have hh : fderiv ℝ u x x = ∑ i, x i • directionalDerivative i u x := by
    conv_lhs => arg 2; rw [← unit_expansion x]
    rw [map_sum]
    simp only [map_smul,directionalDerivative,Runge.unitAxis]
  simp only [radialFlux,hh,flux,Complex.real_smul,Finset.mul_sum,Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re]
  ring

lemma radial_current (a b : ℝ) (u : Point n → ℂ) (x : Point n) :
    current (cutoff a b) u x =
      4 * cutoff a b x * deriv (profile a b) (dot x x) * radialFlux u x := by
  rw [radial_sum,Finset.mul_sum,current]
  apply Finset.sum_congr rfl
  intro i _
  rw [gradient_cutoff]
  ring

lemma profile_changes (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b) :
    ∃ x ∈ Closure.shell n a b, 0 < cutoff a b x ∧ deriv (profile a b) (dot x x) < 0 := by
  have h := profile_c2 a b
  have hlt : a^2 < b^2 := by nlinarith
  obtain ⟨r,hr,hd⟩ := exists_hasDerivAt_eq_slope (profile a b) (deriv (profile a b))
    hlt h.continuous.continuousOn (fun x _ => (h.differentiable (by norm_num) x).hasDerivAt)
  rw [profile_inner ha hab le_rfl,profile_outer ha hab le_rfl,zero_sub] at hd
  let e := Interior.axis hn
  let x := Real.sqrt r • e.val
  have hrp : 0 < r := lt_trans (sq_pos_of_pos ha) hr.1
  have hh : dot x x = r := by
    simp only [x,Runge.dot_scale,e.property,mul_one,Real.sq_sqrt hrp.le]
  refine ⟨x,?_,?_,?_⟩
  · change euclidean x ∈ Icc a b
    rw [euclidean,hh]
    exact ⟨Real.le_sqrt_of_sq_le hr.1.le,(Real.sqrt_le_iff.mpr ⟨(ha.trans hab).le,hr.2.le⟩)⟩
  · rw [cutoff,hh,profile]
    exact Real.smoothTransition.pos_of_pos (div_pos (sub_pos.mpr hr.2) (sub_pos.mpr hlt))
  · rw [hh,hd]
    exact div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hlt)

/-- A continuous sound-soft total field cannot carry strictly one-signed
radial current everywhere across a full obstacle-free shell. -/
theorem no_one_sign (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b)
    (hs : Closure.shell n a b ⊆ exterior c) (hu : ContDiffOn ℝ 2 u (exterior c))
    (he : HelmholtzEquation k u (exterior c)) (h : SoundSoft c u) (σ : ℝ) :
    ∃ x ∈ Closure.shell n a b, σ * radialFlux u x ≤ 0 := by
  by_contra! hw
  have hp := cutoff_c2 n a b
  have hc := cutoff_compact ha hab n
  have hf := cutoff_flat ha hab hs
  obtain ⟨hi,h0⟩ := exterior_current hp hc hf hu he h
  let f (x : Point n) := -σ * current (cutoff a b) u x
  have hnn : 0 ≤ f := by
    intro x
    by_cases hx : x ∈ Closure.shell n a b
    · change 0 ≤ -σ * current (cutoff a b) u x
      rw [radial_current,show -σ * (4 * cutoff a b x * deriv (profile a b) (dot x x) *
          radialFlux u x) =
          (4 * cutoff a b x * -deriv (profile a b) (dot x x)) * (σ * radialFlux u x) by ring]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (Real.smoothTransition.nonneg _)) (neg_nonneg.mpr (profile_nonpos ha hab _))) (hw x hx).le
    · have hn' := (current_off (cutoff_flat ha hab Subset.rfl) hx u).eq_of_nhds
      change 0 ≤ -σ * current (cutoff a b) u x
      rw [hn',mul_zero]
  obtain ⟨x,hx,hp',hd⟩ := profile_changes hn ha hab
  have hpos : 0 < f x := by
    change 0 < -σ * current (cutoff a b) u x
    rw [radial_current]
    have hl := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<4) hp') (neg_pos.mpr hd)) (hw _ hx)
    linarith
  have hpint : 0 < ∫ x, f x := integral_pos_of_integrable_nonneg_nonzero
    (continuous_const.mul (current_continuous hp hf (exterior_open c) hu))
    (hi.const_mul _) hnn hpos.ne'
  rw [show (∫ x, f x) = -σ * ∫ x, current (cutoff a b) u x from integral_const_mul _ _,
    h0,mul_zero] at hpint
  exact lt_irrefl _ hpint

end Conservation
end Passive
end
