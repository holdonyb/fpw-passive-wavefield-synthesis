import Passive.InteriorGreen

/-! Split any exterior germ into a regular background and its outgoing response. -/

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
variable {V K U C : Set (Point n)} {x y : Point n} {p q : Point n → ℝ}
  {v : Point n → ℂ}

lemma both_cut (hp : Cut K U p) (hq : Cut C V q) (hC : C ⊆ K) (hV : V ⊆ U) :
    tsupport (fun z => p z - q z) ⊆ U ∩ Cᶜ := by
  intro z hz
  refine ⟨((tsupport_sub p q).trans (union_subset hp.supp (hq.supp.trans hV))) hz,?_⟩
  intro h
  apply notMem_tsupport_iff_eventuallyEq.mpr _ hz
  filter_upwards [hp.one _ (hC h), hq.one _ h] with t ht ht'
  exact sub_eq_zero.mpr (ht.trans ht'.symm)

lemma screen_compare (R : Radial n k) (hn : 2 ≤ n)
    (hp : Cut K U p) (hq : Cut C V q) (hC : C ⊆ K) (hV : V ⊆ U)
    (hf : ∀ y ∈ V, p =ᶠ[𝓝 y] fun _ => 1)
    (ho : IsOpen (U ∩ Cᶜ)) (hu : ContDiffOn ℝ 2 v (U ∩ Cᶜ))
    (he : HelmholtzEquation k v (U ∩ Cᶜ))
    (hy : y ∈ V) (hz : y ∉ tsupport q) :
    v y = -(mass n : ℂ)⁻¹ * screened R p v y + (mass n : ℂ)⁻¹ * screened R q v y := by
  have hv : ∀ x ∈ U ∩ Cᶜ, GoodAt k v x := fun x hx =>
    ⟨hu.contDiffAt (ho.mem_nhds hx),he x hx⟩
  have hs : q =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hz
  have h1 : y ∈ U ∩ Cᶜ := by
    refine ⟨hV hy,fun h => ?_⟩
    exact one_ne_zero ((hq.one y h).eq_of_nhds.symm.trans hs.eq_of_nhds)
  have h2 : (fun z => p z - q z) =ᶠ[𝓝 y] fun _ => 1 := by
    filter_upwards [hf y hy,hs] with z h h' using by simp [h,h']
  have h := screen_green R hn ho h1 (hp.deriv.sub hq.deriv) (hp.compact.sub hq.compact)
    (both_cut hp hq hC hV) h2 hv
  have h3 := hp.supports hu ho (fun _ h => ⟨h.1,fun t => h.2 (hC t)⟩)
  have h4 := hq.supports hu ho (fun _ h => ⟨hV h.1,h.2⟩)
  have hi := (h3.evaluate R (off_band (hf y hy))).1
  have hj := (h4.evaluate R (off_band hs)).1
  have h5 : screened R (fun z => p z - q z) v y = screened R p v y - screened R q v y := by
    unfold screened
    rw [← integral_sub hi hj]
    exact integral_congr_ae (Eventually.of_forall (pairing_sub hp.deriv hq.deriv _ _))
  rw [h5] at h
  apply mul_left_cancel₀ (mass_ne hn)
  rw [← h]
  field_simp [mass_ne hn]
  ring

variable {A : Rig n} {b : ℝ}

lemma rigid_compact (A : Rig n) : IsCompact A.config.carrier :=
  A.config.balls.finite_toSet.isCompact_biUnion (fun a _ => ball_compact a)

lemma Permitted.rigid (h : Permitted K b A) : A.config.carrier ⊆ filled K := by
  intro x hx
  obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨i,rfl⟩ := A.memConfig.mp ha
  exact h.2 i hx

/-- An exterior correction and a background which is regular across all
balls. Equality with the original field is local to the open exterior. -/
structure Splits (k : ℝ) (K : Set (Point n)) (A : Rig n) (v : Point n → ℂ) where
  U : Set (Point n)
  opened : IsOpen U
  surrounding : filled K ⊆ U
  F : Point n → ℂ
  free : ∀ x ∈ U, Regular k F x
  W : Beam A k
  cancels : Cancels F W
  agrees : ∀ x ∈ U ∩ A.zone, v x = F x + W.f x

lemma make_beam (ha : Permitted K b A) (L : Local k K A v)
    (ho : IsOpen V) (hV : filled K ⊆ V) {F w : Point n → ℂ}
    (hf : ∀ x ∈ V, Regular k F x) (hw : ∀ x ∈ A.zone, Regular k w x)
    (hout : Radiates k w) (h : ∀ y ∈ V, w y = v y - F y) :
    Nonempty (Splits k K A v) := by
  have hr (i : A.J) (u : Sph n) := hV (ha.fits i u)
  let d : A.Input := fun i => ⟨fun u => -F (rim (A.b i) u.val), by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact ((hf _ (hr i u)).smooth.continuousAt.comp
      (f := fun z : Sph n => rim (A.b i) z.val)
      ((rimCont (A.b i)).comp continuous_subtype_val).continuousAt).neg⟩
  have ht (i : A.J) (u : Sph n) :
      Tendsto w (𝓝[A.zone] (rim (A.b i) u.val)) (𝓝 (d i u)) := by
    have he := (L.trace i u).sub
      ((hf _ (hr i u)).smooth.continuousAt.continuousWithinAt (s := A.zone)).tendsto
    rw [zero_sub] at he
    apply he.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hr i u))] with y hy
    exact (h y hy).symm
  let W : Beam A k := ⟨w,d,hw,ht,hout⟩
  refine ⟨V,ho,hV,F,hf,W,fun _ _ => rfl,fun x hx => ?_⟩
  change v x = F x + w x
  rw [h x hx.1]
  abel

lemma glue_correction (ha : Permitted K b A) (L : Local k K A v)
    (ho : IsOpen V) (hV : filled K ⊆ V) {F Q : Point n → ℂ}
    (hf : ∀ x ∈ V, Regular k F x)
    (hv : ∀ x ∈ V ∩ A.zone, Regular k v x)
    (hc : IsCompact C) (hs : C ⊆ V)
    (hq : ∀ x ∉ C, Regular k Q x) (hout : Radiates k Q)
    (hh : ∀ y ∈ V, y ∉ C → v y = F y + Q y) : Nonempty (Splits k K A v) := by
  classical
  let w := V.piecewise (fun y => v y - F y) Q
  have h (y : Point n) (hy : y ∈ V) : w y = v y - F y :=
    piecewise_eq_of_mem V _ _ hy
  have he (x : Point n) (hx : x ∉ C) : w =ᶠ[𝓝 x] Q := by
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with y hy
    by_cases ht : y ∈ V
    · rw [h _ ht,hh _ ht hy]
      abel
    exact piecewise_eq_of_notMem V _ _ ht
  refine make_beam ha L ho hV hf ?_
    (rad_transfer hout ((off_compact hc).mono fun _ hx => he _ hx)) h
  intro x hx
  by_cases ht : x ∈ V
  · apply ((hv x ⟨ht,hx⟩).add ((hf x ht).mul (-1))).congr
    filter_upwards [ho.mem_nhds ht] with y hy
    simp [h y hy,sub_eq_add_neg]
  have hi : x ∉ C := fun h => ht (hs h)
  exact (hq x hi).congr (he x hi)

/-- Separate a local solution into a field defined through the holes and an
outgoing correction. Both cutoffs avoid all boundaries at once. -/
theorem split_local (hn : 2 ≤ n) (hk : 0 < k) (hK : IsCompact K)
    (ha : Permitted K b A) (L : Local k K A v) : Nonempty (Splits k K A v) := by
  let R := RadialKernel.build hn hk
  obtain ⟨p,hp⟩ := make_cut (compact_filled hn hK) L.opened L.surrounding
  let V := L.U ∩ interior {x | p x = 1}
  have ho : IsOpen V := L.opened.inter isOpen_interior
  have hf : filled K ⊆ V := subset_inter L.surrounding hp.near
  have hone (x : Point n) (hx : x ∈ V) : p =ᶠ[𝓝 x] fun _ => 1 :=
    mem_interior_iff_mem_nhds.mp hx.2
  let C := A.config.carrier
  have hz : Cᶜ = A.zone := A.exteriorConfig
  have hC : C ⊆ filled K := ha.rigid
  obtain ⟨q,hq⟩ := make_cut (rigid_compact A) ho (hC.trans hf)
  have hU : IsOpen (L.U ∩ Cᶜ) := by rw [hz]; exact L.opened.inter A.zoneOpen
  have hu : ContDiffOn ℝ 2 v (L.U ∩ Cᶜ) := by rw [hz]; exact L.two
  have he : HelmholtzEquation k v (L.U ∩ Cᶜ) := by rw [hz]; exact L.pde
  have h1 : Supports p v := hp.supports hu hU (fun _ h => ⟨h.1,fun t => h.2 (hC t)⟩)
  have h2 : Supports q v := hq.supports hu hU (fun _ h => ⟨h.1.1,h.2⟩)
  let F := fun x => -(mass n : ℂ)⁻¹ * screened R p v x
  let Q := fun x => (mass n : ℂ)⁻¹ * screened R q v x
  refine glue_correction (F := F) (Q := Q) ha L ho hf
    (fun x hx => (h1.regular R (off_band (hone x hx))).mul _)
    (fun x hx => classical_regular hn R (L.opened.inter A.zoneOpen)
      L.two L.pde ⟨hx.1.1,hx.2⟩)
    hq.compact hq.supp
    (fun x hx => (h2.regular R (fun h => hx (band_sub q h))).mul _)
    (radiating_mul (h2.radiating R) _) (fun y hy hy' => ?_)
  exact screen_compare R hn hp hq hC inter_subset_left hone hU hu he hy hy'
end Cavity
end Passive
end
