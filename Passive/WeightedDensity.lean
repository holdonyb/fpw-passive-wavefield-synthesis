import Passive.RadialMoments
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Vanishing radial moments force pointwise vanishing on a whole ball
by real Stone–Weierstrass and a positive radial profile. -/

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
variable {S : Set (Point n)}

lemma transfer (G u f : Point n → ℂ) (x : Point n) :
    Runge.conv G (fun y => f y * u y) x =
      Runge.conv (fun y => G y * u (x-y)) f x := by
  apply integral_congr_ae
  filter_upwards with y
  ring

lemma Silent.real_mul (hu : Silent r S u) (hr : 0 < r) (hs : IsOpen S)
    {f : Point n → ℝ} (hf : Continuous f) :
    Silent r S (fun y => (f y : ℂ) * u y) := by
  have hfc := Complex.continuous_ofReal.comp hf
  refine ⟨hfc.mul hu.1, fun g hg x hx => ?_⟩
  let W := fun y : Point n => weight g y * u (x-y)
  have hw : Continuous W :=
    hg.weight_cont.mul (hu.1.comp (continuous_const.sub continuous_id))
  have hc : HasCompactSupport W := (hg.weight_compact hr).mul_right (f' := fun y => u (x-y))
  rw [transfer]
  by_contra hne
  obtain ⟨ε,hε,hsmall⟩ := exists_pos_mul_lt (norm_pos_iff.mpr hne) (∫ y, ‖W y‖)
  have hK : IsCompact ((fun y => x-y) '' tsupport W) :=
    hc.image (continuous_const.sub continuous_id)
  obtain ⟨p,hp,hclose⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (multipliers_separate hr hs) ⟨f,hf⟩ hK hε
  have hp' := (hp u hu).2 g hg x hx
  rw [transfer] at hp'
  have hbound := Runge.conv_error hw hc hfc
    (Complex.continuous_ofReal.comp p.continuous) x (ε := ε) (by
      intro y hy
      change ‖(f (x-y) : ℂ) - (p (x-y) : ℂ)‖ ≤ ε
      rw [norm_sub_rev,← Complex.ofReal_sub,Complex.norm_real]
      exact (hclose _ ⟨y,hy,rfl⟩).le)
  change Runge.conv W (fun y => (p y : ℂ)) x = 0 at hp'
  rw [show (Complex.ofReal ∘ p) = (fun y => (p y : ℂ)) from rfl, hp',sub_zero] at hbound
  exact (not_lt_of_ge hbound) hsmall

lemma Silent.complex_mul (hu : Silent r S u) (hr : 0 < r) (hs : IsOpen S)
    {f : Point n → ℂ} (hf : Continuous f) :
    Silent r S (fun y => f y * u y) := by
  have h₁ := hu.real_mul hr hs (Complex.continuous_re.comp hf)
  have h₂ := hu.real_mul hr hs (Complex.continuous_im.comp hf)
  have h := h₁.add (h₂.const_mul I) hr
  have he : (fun y => f y * u y) =
      fun y => ((f y).re : ℂ) * u y + I * (((f y).im : ℂ) * u y) := by
    funext y
    conv_lhs => rw [← Complex.re_add_im (f y)]
    ring
  rw [he]
  exact h

open scoped ComplexConjugate

lemma Silent.norm_sq (hu : Silent r S u) (hr : 0 < r) (hs : IsOpen S) :
    Silent r S (fun y => (‖u y‖^2 : ℝ)) := by
  have h := hu.complex_mul hr hs (Complex.continuous_conj.comp hu.1)
  simpa only [Function.comp_apply,Complex.conj_mul',Complex.ofReal_pow] using h

/-- The positive profile supported on the physical ball tests the square
norm, so its vanishing integral excludes even one nonzero interior value. -/
lemma Silent.vanish (hu : Silent r S u) (hr : 0 < r) (hs : IsOpen S)
    (hx : x ∈ S) {z : Point n} (hz : euclidean (x - z) < r) : u z = 0 := by
  let g := fun t : ℝ => max (r^2 - t) 0
  have hg : Admissible r g :=
    ⟨(continuous_const.sub continuous_id).max continuous_const,
      fun _ h => max_eq_right (sub_nonpos.mpr h)⟩
  let v : Point n → ℂ := fun y => (‖u y‖^2 : ℝ)
  have hv : Silent r S v := hu.norm_sq hr hs
  let F := fun y : Point n => weight g y * v (x-y)
  have hf : Continuous F := hg.weight_cont.mul (hv.1.comp (continuous_const.sub continuous_id))
  have hi : Integrable F := Runge.conv_integrable hg.weight_cont (hg.weight_compact hr) hv.1 x
  have he (y : Point n) : (F y).re = g (dot y y) * ‖u (x-y)‖^2 := by
    simp only [F,weight,v,← Complex.ofReal_mul,Complex.ofReal_re]
  have hnn : 0 ≤ (fun y => (F y).re) := by
    intro y
    exact (mul_nonneg (le_max_right _ _) (sq_nonneg _)).trans_eq (he y).symm
  by_contra hne
  have hpos : 0 < (F (x-z)).re := by
    rw [he,sub_sub_cancel,← euclidean_sq]
    exact mul_pos (lt_max_of_lt_left (sub_pos.mpr (pow_lt_pow_left₀ hz (enn _) (by decide))))
      (sq_pos_of_pos (norm_pos_iff.mpr hne))
  have hp : 0 < ∫ y, (F y).re := integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp hf) hi.re
    hnn hpos.ne'
  have hzero : (∫ y, F y) = 0 := hv.2 _ hg x hx
  have hi' : (∫ y, (F y).re) = (∫ y, F y).re := integral_re hi
  rw [hi',hzero,Complex.zero_re] at hp
  exact lt_irrefl _ hp

end Continuation
end Conservation
end Passive
end
