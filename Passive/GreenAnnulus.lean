import Passive.GreenTest
import Passive.FarSlope

/-! The three fluxes of a perforated spherical shell. -/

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

lemma slope_cont (n : ℕ) (a b : ℝ) :
    Continuous (slope a b : Point n → ℝ) := by
  have hd := ((profile_c2 a b).continuous_deriv (by norm_num))
  have he : Continuous (fun x : Point n => dot x x) := by unfold dot; fun_prop
  exact (continuous_const.mul (cutoff_c2 n a b).continuous).mul (hd.comp he)

lemma atFlux_off (ha : 0 < a) (hab : a < b) (u v : Point n → ℂ) (hx : x-y ∉ shell n a b) :
    atFlux a b y u v x = 0 := by
  simp [atFlux,slope_vanishes ha hab hx]

lemma atFlux_at (a b : ℝ) (y : Point n)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ContinuousAt (atFlux a b y u v) x := by
  have hc : ContinuousAt (fun z => z-y) x := continuousAt_id.sub continuousAt_const
  have hf (f : Point n → ℂ) (hf : ContDiffAt ℝ 2 f x) :
      ContinuousAt (fun z => D (z-y) f z) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply hc
  exact (Complex.continuous_ofReal.continuousAt.comp
    ((slope_cont n a b).continuousAt.comp hc)).mul
    ((hv.continuousAt.mul (hf u hu)).sub (hu.continuousAt.mul (hf v hv)))

lemma atFlux_integrable (ha : 0 < a) (hab : a < b)
    (hu : ∀ x, x-y ∈ shell n a b → ContDiffAt ℝ 2 u x)
    (hv : ∀ x, x-y ∈ shell n a b → ContDiffAt ℝ 2 v x) :
    Integrable (atFlux a b y u v) := by
  have hK : IsCompact {x | x-y ∈ shell n a b} := by
    convert (shell_compact n a b).image (Homeomorph.subRight y).symm.continuous using 1
    exact congrFun (Homeomorph.subRight y).image_symm.symm _
  have he : Continuous (atFlux a b y u v) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z-y ∈ shell n a b
    · exact atFlux_at a b y (hu z hz) (hv z hz)
    apply (continuousAt_const (y := (0 : ℂ))).congr
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact (atFlux_off ha hab u v hw).symm
  exact he.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK fun _ hx => atFlux_off ha hab u v hx)

lemma square_inner (ha : 0 < a) (hab : a < b) (hx : euclidean (x-y) ≤ a) :
    square a b y x = 1 := by
  have h : cutoff a b (x-y) = 1 := profile_inner ha hab
    (by rw [← euclidean_sq]; exact pow_le_pow_left₀ (enn _) hx _)
  rw [square,h,one_mul]

lemma square_outer (ha : 0 < a) (hab : a < b) (hx : b ≤ euclidean (x-y)) :
    square a b y x = 0 := by
  have h : cutoff a b (x-y) = 0 := profile_outer ha hab
    (by rw [← euclidean_sq]; exact pow_le_pow_left₀ (ha.trans hab).le hx _)
  rw [square,h,zero_mul]

def perforated (a b r R : ℝ) (y z : Point n) :=
  square R (2*R) 0 z - square a b 0 z - square r (2*r) y z

lemma step_dist (x y : Point n) : euclidean y ≤ euclidean x + euclidean (x-y) := by
  rw [ecomm]
  simpa only [add_sub_cancel] using etri x (y-x)

lemma support_perforated {R : ℝ} (ha : 0 < a) (hab : a < b) (hr : 0 < r)
    (hby : b + 2*r < euclidean y) (hyR : euclidean y + 2*r < R)
    (hx : x ∈ tsupport (perforated a b r R y)) :
    a ≤ euclidean x ∧ x ≠ y := by
  have hR : 0 < R := by linarith
  constructor
  · by_contra! h
    apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
    filter_upwards [econt.continuousAt.eventually (gt_mem_nhds h)] with z hz
    change euclidean z < a at hz
    have hz0 : euclidean (z-0) ≤ a := by simpa using hz.le
    have hz1 : 2*r ≤ euclidean (z-y) := by linarith [step_dist z y]
    rw [perforated,square_inner hR (by linarith) (hz0.trans (by linarith)),
      square_inner ha hab hz0,square_outer hr (by linarith) hz1]
    simp
  · rintro rfl
    have h0 : euclidean (x-x) < r := by simpa [ezero]
    apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
    have ht : ContinuousAt (fun z => euclidean (z-x)) x :=
      econt.continuousAt.comp (continuousAt_id.sub continuousAt_const)
    filter_upwards [ht.eventually (gt_mem_nhds h0)] with z hz
    change euclidean (z-x) < r at hz
    have hz0 : euclidean (z-0) ≤ R := by
      rw [sub_zero]
      have hh := step_dist x z
      rw [ecomm] at hh
      linarith
    have hz1 : b ≤ euclidean (z-0) := by rw [sub_zero];linarith [step_dist z x]
    rw [perforated,square_inner hR (by linarith) hz0,
      square_outer ha hab hz1,square_inner hr (by linarith) hz.le]
    simp

lemma pair_integrable (ha : 0 < a) (hab : a < b)
    (hu : ∀ x ∈ shell n a b, ContDiffAt ℝ 2 u x)
    (hv : ∀ x ∈ shell n a b, ContDiffAt ℝ 2 v x) :
    Integrable (pairFlux a b u v) := by
  have ht : atFlux a b 0 u v = pairFlux a b u v := funext fun x => zero_flux a b x u v
  rw [← ht]
  exact atFlux_integrable ha hab (by simpa) (by simpa)

def GoodAt (k : ℝ) (u : Point n → ℂ) (x : Point n) : Prop :=
  ContDiffAt ℝ 2 u x ∧ HelmholtzOperator k u x = 0

lemma flux_decompose {R : ℝ} (ha : 0 < a) (hab : a < b) (hr : 0 < r)
    (hby : b + 2*r < euclidean y) (hyR : euclidean y + 2*r < R)
    (hu : ∀ x, a ≤ euclidean x → GoodAt k u x)
    (hv : ∀ x, x ≠ y → GoodAt k v x) :
    (∫ x, pairFlux R (2*R) u v x) =
      (∫ x, pairFlux a b u v x) + ∫ x, atFlux r (2*r) y u v x := by
  have hR : 0 < R := by linarith
  have hR2 : R < 2*R := by linarith
  have hr2 : r < 2*r := by linarith
  have hi := green_identity (k := k) (p := perforated a b r R y) (u := u) (v := v)
    (((square_c1 R (2*R) 0).sub (square_c1 a b 0)).sub (square_c1 r (2*r) y))
    (((square_compact hR hR2 0).sub (square_compact ha hab 0)).sub (square_compact hr hr2 y))
    (fun z hz => hu z (support_perforated ha hab hr hby hyR hz).1)
    (fun z hz => hv z (support_perforated ha hab hr hby hyR hz).2)
  have h1 : Integrable (pairFlux R (2*R) u v) := by
    refine pair_integrable hR hR2 (fun z hz => (hu z (le_trans ?_ hz.1)).1)
      (fun z hz => (hv z fun h => ?_).1)
    · linarith
    · subst z
      linarith [hz.1]
  have h2 : Integrable (pairFlux a b u v) := by
    refine pair_integrable ha hab (fun z hz => (hu z hz.1).1)
      (fun z hz => (hv z fun h => ?_).1)
    subst z
    linarith [hz.2]
  have h3 : Integrable (atFlux r (2*r) y u v) := by
    refine atFlux_integrable hr hr2 (fun z hz => (hu z ?_).1)
      (fun z hz => (hv z fun h => ?_).1)
    · linarith [hz.2,step_dist z y]
    · subst z
      have he := hz.1
      rw [sub_self,ezero] at he
      linarith
  have h : pairing (perforated a b r R y) u v =
      fun x => pairFlux R (2*R) u v x - pairFlux a b u v x - atFlux r (2*r) y u v x := by
    ext1 z
    unfold perforated
    rw [pairing_sub ((square_c1 R (2*R) 0).sub (square_c1 a b 0))
      (square_c1 r (2*r) y),pairing_sub (square_c1 R (2*R) 0) (square_c1 a b 0)]
    simp only [square_flux,zero_flux]
  have he := hi.2
  have h12 : Integrable (fun z => pairFlux R (2*R) u v z - pairFlux a b u v z) := h1.sub h2
  rw [h,integral_sub h12 h3,integral_sub h1 h2] at he
  linear_combination he

end Conservation
end Passive
end
