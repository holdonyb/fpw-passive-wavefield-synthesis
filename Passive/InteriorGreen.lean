import Passive.Screened

/-! Representation by a screened kernel and smoothness of any interior C² Helmholtz solution. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Cavity
open Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open Conservation
variable {p q : Point n → ℝ} {u : Point n → ℂ} {x y : Point n}
variable {U V K : Set (Point n)}

/-- A compactly supported cutoff equal to one on a neighborhood of K. -/
structure Cut (K U : Set (Point n)) (p : Point n → ℝ) : Prop where
  deriv : ContDiff ℝ 1 p
  compact : HasCompactSupport p
  supp : tsupport p ⊆ U
  one : ∀ x ∈ K, p =ᶠ[𝓝 x] fun _ => 1

lemma make_cut (hc : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ p, Cut K U p := by
  rcases K.eq_empty_or_nonempty with rfl|hn
  · exact ⟨0,contDiff_const,by simp [HasCompactSupport],by simp,by simp⟩
  obtain ⟨R,hR⟩ := hc.isBounded.subset_ball 0
  let V := U ∩ ball (0 : Point n) R
  have hv : IsOpen V := ho.inter isOpen_ball
  obtain ⟨a,ha,hd,_⟩ := hv.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hn hd.continuous.norm.continuousOn
  have hp : 0 < ‖a x‖ := by
    rw [norm_pos_iff, ← Function.mem_support, ha]
    exact ⟨hs hx,hR hx⟩
  let c : ContDiffBump (0:ℝ) := ⟨‖a x‖/4, ‖a x‖/2, by linarith, by linarith⟩
  let p (y : Point n) := 1 - c (a y)
  have ht : tsupport p ⊆ V := by
    intro z hz
    by_contra h
    have hz0 : a z = 0 := by simpa [← ha, Function.mem_support] using h
    have he : Tendsto a (𝓝 z) (𝓝 0) := hz0 ▸ hd.continuous.tendsto z
    apply notMem_tsupport_iff_eventuallyEq.mpr _ hz
    filter_upwards [he c.eventuallyEq_one] with t ht'
    change c (a t) = 1 at ht'
    simp [p,ht']
  have h1 : ContDiff ℝ 1 a := hd.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  refine ⟨p,contDiff_const.sub ((c.contDiff (n := 1)).comp h1),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport p)
      (ht.trans (inter_subset_right.trans ball_subset_closedBall)),ht.trans inter_subset_left,?_⟩
  intro z hz
  have hl : ‖a x‖ ≤ ‖a z‖ := hmin.le hz
  have ha' : ‖a x‖/2 < ‖a z‖ := by linarith
  filter_upwards [(isOpen_lt continuous_const hd.continuous.norm).mem_nhds ha'] with t h
  have hb : c (a t) = 0 := c.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt h)
  simp [p,hb]

lemma Cut.near (h : Cut K U p) : K ⊆ interior {x | p x = 1} :=
  fun x hx => mem_interior_iff_mem_nhds.mpr (h.one x hx)

lemma Cut.avoids (h : Cut K U p) : band p ⊆ U \ K := by
  intro x hx
  exact ⟨h.supp (band_sub p hx),fun ht => off_band (h.one x ht) hx⟩

lemma Cut.supports (h : Cut K U p) (hv : ContDiffOn ℝ 2 u V) (ho : IsOpen V)
    (hs : U \ K ⊆ V) : Supports p u :=
  ⟨h.deriv,h.compact, fun _ hx => hv.contDiffAt (ho.mem_nhds (hs (h.avoids hx)))⟩

lemma screen_subset {r δ : ℝ} (hr : 0 < r) (ht : 2*r < δ)
    (hc : closedBall y δ ⊆ U) : tsupport (square r (2*r) y) ⊆ U := by
  intro x hx
  apply hc
  apply mem_closedBall.mpr
  rw [dist_eq_norm]
  apply (norm_le_e _).trans
  by_contra! h
  apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
  have he : ContinuousAt (fun z => euclidean (z-y)) x :=
    econt.continuousAt.comp (continuousAt_id.sub continuousAt_const)
  filter_upwards [he.eventually (lt_mem_nhds (ht.trans h))] with z hz
  exact square_outer hr (by linarith) (le_of_lt hz)

lemma screen_hole {r : ℝ} (hr : 0 < r) (h : p =ᶠ[𝓝 y] fun _ => 1) :
    y ∉ tsupport (fun x => p x - square r (2*r) y x) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  have h0 : euclidean (y-y) < r := by simpa [ezero]
  have ht : ContinuousAt (fun z => euclidean (z-y)) y :=
    econt.continuousAt.comp (continuousAt_id.sub continuousAt_const)
  filter_upwards [h,ht.eventually (gt_mem_nhds h0)] with z hz h'
  exact sub_eq_zero.mpr (hz.trans (square_inner hr (by linarith) (le_of_lt h')).symm)

lemma screen_annulus {r δ : ℝ} (hr : 0 < r) (ht : 2*r < δ)
    (hc : closedBall y δ ⊆ U) (hx : x-y ∈ Closure.shell n r (2*r)) :
    x ∈ U ∧ x ≠ y := by
  refine ⟨hc (mem_closedBall.mpr ?_),?_⟩
  · rw [dist_eq_norm]
    exact (norm_le_e _).trans (hx.2.trans ht.le)
  intro he
  have hh := hx.1
  rw [he,sub_self,ezero] at hh
  exact hr.not_ge hh

variable (R : Radial n k)

lemma screen_green (hn : 2 ≤ n) (ho : IsOpen U) (hy : y ∈ U)
    (hp : ContDiff ℝ 1 p) (hc : HasCompactSupport p) (hs : tsupport p ⊆ U)
    (h : p =ᶠ[𝓝 y] fun _ => 1) (hu : ∀ x ∈ U, GoodAt k u x) :
    -screened R p u y = mass n * u y := by
  have hv (x : Point n) (hx : x ≠ y) : GoodAt k (pole R y) x := by
    have ht := pole_regular R (epos (sub_ne_zero.mpr hx))
    exact ⟨Outer.twice ht,ht.pde⟩
  have hw : Supports p u := ⟨hp,hc,fun x hx => (hu x (hs (band_sub _ hx))).1⟩
  have hi := (hw.evaluate R (off_band h)).1
  refine contact hn ((pole_limits R hn y).contact hn (hu y hy).1) ?_
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hy)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos hδ))] with r hr ht
  change 0 < r at hr
  change r < δ/2 at ht
  have ht' : 2*r < δ := by linarith
  have hr2 : r < 2*r := by linarith
  have hs' : tsupport (fun x => p x - square r (2*r) y x) ⊆ U :=
    (tsupport_sub _ _).trans (union_subset hs (screen_subset hr ht' hd))
  have hh := (green_identity (k := k) (p := fun x => p x - square r (2*r) y x)
    (u := u) (v := pole R y) (hp.sub (square_c1 r _ _)) (hc.sub (square_compact hr hr2 _))
    (fun x hx => hu x (hs' hx))
    (fun x hx => hv x (fun he => screen_hole hr h (he ▸ hx)))).2
  have ha : Integrable (atFlux r (2*r) y u (pole R y)) :=
    atFlux_integrable hr hr2
      (fun z hz => (hu z (screen_annulus hr ht' hd hz).1).1)
      (fun z hz => (hv z (screen_annulus hr ht' hd hz).2).1)
  refine ⟨ha,?_⟩
  have he : pairing (fun x => p x - square r (2*r) y x) u (pole R y) =
      fun z => pairing p u (pole R y) z - atFlux r (2*r) y u (pole R y) z := by
    funext z
    rw [pairing_sub hp (square_c1 _ _ _), square_flux]
  rw [he,integral_sub hi ha] at hh
  unfold screened
  linear_combination -hh

lemma mass_ne (hn : 2 ≤ n) : (mass n : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (mass_positive hn).ne'

/-- A classical local Helmholtz solution has unrestricted interior regularity.
No boundary regularity is needed. -/
lemma classical_regular (hn : 2 ≤ n) (R : Radial n k) (ho : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (he : HelmholtzEquation k u U) (hx : x ∈ U) :
    Regular k u x := by
  obtain ⟨t,h⟩ := make_cut isCompact_singleton ho (singleton_subset_iff.mpr hx)
  have hg (y : Point n) (hy : y ∈ U) : GoodAt k u y :=
    ⟨hu.contDiffAt (ho.mem_nhds hy),he y hy⟩
  have ht : Supports t u := h.supports hu ho sdiff_subset
  have ha := h.one x (mem_singleton x)
  apply ((ht.regular R (off_band ha)).mul (-(mass n : ℂ)⁻¹)).congr
  filter_upwards [ho.mem_nhds hx,isOpen_interior.mem_nhds
    (h.near (mem_singleton x))] with y hy h'
  have ht' : t =ᶠ[𝓝 y] fun _ => 1 := mem_interior_iff_mem_nhds.mp h'
  have hf := screen_green R hn ho hy h.deriv h.compact h.supp ht' hg
  rw [neg_mul,← mul_neg,hf,inv_mul_cancel_left₀ (mass_ne hn)]

theorem local_smooth (hn : 2 ≤ n) (hk : 0 < k) (ho : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (he : HelmholtzEquation k u U) :
    ContDiffOn ℝ ∞ u U :=
  fun _ hx => (classical_regular hn (RadialKernel.build hn hk) ho hu he hx).smooth.contDiffWithinAt
end Cavity
end Passive
end
