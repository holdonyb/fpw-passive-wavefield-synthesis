import Passive.LocalControl
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Vanishing local radial averages are preserved by multiplication by coordinates.
Integrating each profile from the cutoff gives a compactly supported C¹
profile whose derivative is the original profile. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
namespace Continuation
variable {n : ℕ}
variable {r : ℝ} {k : ℝ} {x : Point n} {u : Point n → ℂ}

variable {g : ℝ → ℝ} {S : Set (Point n)}

def Admissible (r : ℝ) (g : ℝ → ℝ) : Prop :=
  Continuous g ∧ ∀ t, r^2 ≤ t → g t = 0

def weight (g : ℝ → ℝ) (y : Point n) : ℂ := g (dot y y)

def primitive (r : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in r^2..t, g s

lemma Admissible.weight_cont (hg : Admissible r g) :
    Continuous (weight g : Point n → ℂ) :=
  Complex.continuous_ofReal.comp
    (hg.1.comp (dotCont.comp (continuous_id.prodMk continuous_id)))

lemma Admissible.weight_support (hg : Admissible r g) (hr : 0 < r) :
    tsupport (weight g : Point n → ℂ) ⊆ closedBall 0 r := by
  refine closure_minimal ?_ isClosed_closedBall
  intro y hy
  rw [mem_closedBall,dist_zero_right]
  refine (norm_le_e _).trans ?_
  by_contra! h
  have hle : r^2 ≤ dot y y := by
    rw [← euclidean_sq]
    exact pow_le_pow_left₀ hr.le h.le 2
  exact hy (by simp [weight,hg.2 _ hle])

lemma Admissible.weight_compact (hg : Admissible r g) (hr : 0 < r) :
    HasCompactSupport (weight g : Point n → ℂ) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hg.weight_support hr)

lemma Admissible.primitive_deriv (hg : Admissible r g) (t : ℝ) :
    HasDerivAt (primitive r g) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.1.intervalIntegrable _ _)
    (hg.1.stronglyMeasurableAtFilter _ _) hg.1.continuousAt

lemma Admissible.primitive_smooth (hg : Admissible r g) :
    ContDiff ℝ 1 (primitive r g) := by
  have hd : deriv (primitive r g) = g := funext fun t => (hg.primitive_deriv t).deriv
  exact contDiff_one_iff_deriv.mpr
    ⟨fun t => (hg.primitive_deriv t).differentiableAt, hd.symm ▸ hg.1⟩

lemma Admissible.prim (hg : Admissible r g) : Admissible r (primitive r g) := by
  refine ⟨hg.primitive_smooth.continuous, fun t ht => ?_⟩
  have h : EqOn g (fun _ => 0) (uIcc (r^2) t) := by
    rw [uIcc_of_le ht]
    exact fun s hs => hg.2 s hs.1
  rw [primitive,intervalIntegral.integral_congr h]
  simp

lemma Admissible.primitive_weight_smooth (hg : Admissible r g) :
    ContDiff ℝ 1 (weight (primitive r g) : Point n → ℂ) := by
  have h : ContDiff ℝ 1 (fun y : Point n => dot y y) := by unfold dot; fun_prop
  exact Complex.ofRealCLM.contDiff.comp (hg.primitive_smooth.comp h)

lemma Admissible.primitive_weight_deriv (hg : Admissible r g) (y v : Point n) :
    fderiv ℝ (weight (primitive r g)) y v = 2 * dot y v * weight g y := by
  have hq : HasFDerivAt (fun z : Point n => dot z z) (eform y + eform y) y := by
    unfold dot eform
    rw [← Finset.sum_add_distrib]
    exact HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i y).fun_mul (hasFDerivAt_apply i y)
  have h := Complex.ofRealCLM.hasFDerivAt.comp y
    ((hg.primitive_deriv (dot y y)).comp_hasFDerivAt (f := fun z : Point n => dot z z) y hq)
  change fderiv ℝ (Complex.ofRealCLM ∘ primitive r g ∘ (fun z : Point n => dot z z)) y v = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply,smul_apply,
    add_apply,eform_apply,smul_eq_mul,Complex.ofRealCLM_apply,
    Complex.ofReal_mul,Complex.ofReal_add,weight]
  ring

/-- Differentiate a convolution by passing the derivative to a C¹ kernel. -/
lemma conv_diff {G : Point n → ℂ} (hG : ContDiff ℝ 1 G)
    (hc : HasCompactSupport G) (hu : Continuous u) (x v : Point n) :
    fderiv ℝ (Runge.conv G u) x v = ∫ y, (fderiv ℝ G y v) * u (x - y) := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  have h := hc.hasFDerivAt_convolution_left L hG
    (hu.locallyIntegrable (μ := volume)) x
  have hi := ((hc.fderiv ℝ).convolutionExists_left
    (ContinuousLinearMap.precompL (Point n) L) (hG.continuous_fderiv one_ne_zero)
    (hu.locallyIntegrable (μ := volume)) x).integrable
  change fderiv ℝ (convolution G u L volume) x v = _
  rw [h.fderiv]
  exact ContinuousLinearMap.integral_apply hi v

/-- A continuous field is silent on S if every admissible local radial
average vanishes at each center of S. -/
def Silent (r : ℝ) (S : Set (Point n)) (u : Point n → ℂ) : Prop :=
  Continuous u ∧ ∀ g, Admissible r g → ∀ x ∈ S, Runge.conv (weight g) u x = 0

lemma Silent.linear (hu : Silent r S u) (hr : 0 < r) (hs : IsOpen S) (v : Point n) :
    Silent r S (fun y => (dot y v : ℂ) * u y) := by
  have hv : Continuous (fun y : Point n => (dot y v : ℂ) * u y) :=
    (Complex.continuous_ofReal.comp (dotCont.comp (continuous_id.prodMk continuous_const))).mul hu.1
  refine ⟨hv, fun g hg x hx => ?_⟩
  have hz : Runge.conv (weight (primitive r g)) u =ᶠ[𝓝 x] (fun _ => 0) :=
    Filter.mem_of_superset (hs.mem_nhds hx) (fun y hy => hu.2 _ hg.prim y hy)
  have hd : fderiv ℝ (Runge.conv (weight (primitive r g)) u) x v = 0 := by
    rw [hz.fderiv_eq]
    simp
  rw [conv_diff hg.primitive_weight_smooth (hg.prim.weight_compact hr) hu.1] at hd
  have he : (∫ y, (fderiv ℝ (weight (primitive r g)) y v) * u (x - y)) =
      2 * ((dot x v : ℂ) * Runge.conv (weight g) u x -
        Runge.conv (weight g) (fun y => (dot y v : ℂ) * u y) x) := by
    rw [Runge.conv,Runge.conv,← integral_const_mul,← integral_sub
      ((Runge.conv_integrable hg.weight_cont (hg.weight_compact hr) hu.1 x).const_mul _)
      (Runge.conv_integrable hg.weight_cont (hg.weight_compact hr) hv x),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [hg.primitive_weight_deriv,dotMinus,Complex.ofReal_sub]
    ring
  rw [he,hu.2 g hg x hx,mul_zero,zero_sub] at hd
  exact neg_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left two_ne_zero)

lemma Silent.const_mul (hu : Silent r S u) (c : ℂ) :
    Silent r S (fun y => c * u y) := by
  refine ⟨continuous_const.mul hu.1, fun g hg x hx => ?_⟩
  calc
    _ = c * Runge.conv (weight g) u x := by
      rw [Runge.conv,Runge.conv,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      ring
    _ = 0 := by rw [hu.2 g hg x hx,mul_zero]

lemma Silent.add {v : Point n → ℂ} (hu : Silent r S u) (hv : Silent r S v) (hr : 0 < r) :
    Silent r S (fun y => u y + v y) := by
  refine ⟨hu.1.add hv.1, fun g hg x hx => ?_⟩
  calc
    _ = Runge.conv (weight g) u x + Runge.conv (weight g) v x := by
      rw [Runge.conv,Runge.conv,Runge.conv,← integral_add
        (Runge.conv_integrable hg.weight_cont (hg.weight_compact hr) hu.1 x)
        (Runge.conv_integrable hg.weight_cont (hg.weight_compact hr) hv.1 x)]
      simp only [mul_add]
    _ = 0 := by rw [hu.2 g hg x hx,hv.2 g hg x hx,add_zero]

/-- Pointwise multipliers that preserve all vanishing radial moments. -/
def multipliers (hr : 0 < r) (S : Set (Point n)) : Subalgebra ℝ C(Point n, ℝ) where
  carrier := {f | ∀ u, Silent r S u → Silent r S (fun y => (f y : ℂ) * u y)}
  mul_mem' := by
    intro a b ha hb u hu
    simpa only [ContinuousMap.mul_apply,Complex.ofReal_mul,mul_assoc] using ha _ (hb u hu)
  add_mem' := by
    intro a b ha hb u hu
    simpa only [ContinuousMap.add_apply,Complex.ofReal_add,add_mul] using (ha u hu).add (hb u hu) hr
  algebraMap_mem' := fun a u hu => hu.const_mul a

lemma multipliers_separate (hr : 0 < r) (hs : IsOpen S) :
    (multipliers hr S).SeparatesPoints := by
  intro x y hxy
  let v := x - y
  let f : C(Point n, ℝ) :=
    ⟨fun z => dot z v,dotCont.comp (continuous_id.prodMk continuous_const)⟩
  have hf : f ∈ multipliers hr S := fun _ hu => hu.linear hr hs v
  refine ⟨_,⟨f,hf,rfl⟩,?_⟩
  change dot x v ≠ dot y v
  rw [← sub_ne_zero,← dotMinus]
  exact Interior.dot_ne (sub_ne_zero.mpr hxy)

end Continuation
end Conservation
end Passive
end
