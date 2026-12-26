import Passive.SourceLayer
import Passive.LocalData

/-! Green pairing as a compact volume layer. Only interior C² regularity on the gradient support is needed. -/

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

def band (p : Point n → ℝ) := tsupport (fderiv ℝ p)

lemma off_band {a : ℝ} (h : p =ᶠ[𝓝 x] fun _ => a) : x ∉ band p := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [h.fderiv (𝕜 := ℝ)] with z hz
  simpa using hz

lemma band_sub (p : Point n → ℝ) : band p ⊆ tsupport p := fun _ hx =>
  Classical.byContradiction fun h => off_band (a := 0) (notMem_tsupport_iff_eventuallyEq.mp h) hx

lemma band_off (i : Fin n) (h : x ∉ band p) : grad i p x = 0 := by
  have hs := (notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds
  rw [grad,hs]
  rfl

def charge (p : Point n → ℝ) (u : Point n → ℂ) (i : Fin n) (x : Point n) : ℂ :=
  (grad i p x : ℂ) * directionalDerivative i u x

def moment (p : Point n → ℝ) (u : Point n → ℂ) (i : Fin n) (x : Point n) : ℂ :=
  (grad i p x : ℂ) * u x

variable (R : Radial n k)

def screened (p : Point n → ℝ) (u : Point n → ℂ) (y : Point n) :=
  ∫ z, pairing p u (pole R y) z

def part (p : Point n → ℝ) (u : Point n → ℂ) (i : Fin n) (y : Point n) :=
  potential (monopole R) (charge p u i) y +
  potential (dipole R (Runge.unitAxis i)) (moment p u i) y

lemma part_eq (hx : x ∉ band p) (i : Fin n) (z : Point n) :
    (grad i p z : ℂ) * joint i u (pole R x) z =
      charge p u i z * monopole R (x,z) +
        moment p u i z * dipole R (Runge.unitAxis i) (x,z) := by
  by_cases h : z = x
  · subst z
    simp [charge,moment,band_off i hx]
  have he : directionalDerivative i (pole R x) z =
      -dipole R (Runge.unitAxis i) (x,z) := opposite R h _
  rw [charge,moment,monopole,joint,he,show pole R x z = pole R z x by unfold pole; rw [ecomm]]
  ring

structure Supports (p : Point n → ℝ) (u : Point n → ℂ) : Prop where
  deriv : ContDiff ℝ 1 p
  compact : HasCompactSupport p
  smooth : ∀ x ∈ band p, ContDiffAt ℝ 2 u x

lemma Supports.finite (h : Supports p u) : IsCompact (band p) := h.compact.fderiv ℝ

lemma Supports.charges (h : Supports p u) (i : Fin n) :
    ContinuousOn (charge p u i) (band p) ∧ ∀ z ∉ band p, charge p u i z = 0 := by
  refine ⟨fun z hz => ?_, fun z hz => by simp [charge,band_off i hz]⟩
  exact (((grad_cont h.deriv i).continuousAt.ofReal).mul
    (dir_c1 (h.smooth z hz) i).continuousAt).mono_left nhdsWithin_le_nhds

lemma Supports.moments (h : Supports p u) (i : Fin n) :
    ContinuousOn (moment p u i) (band p) ∧ ∀ z ∉ band p, moment p u i z = 0 := by
  refine ⟨fun z hz => ?_, fun z hz => by simp [moment,band_off i hz]⟩
  exact (((grad_cont h.deriv i).continuousAt.ofReal).mul
    (h.smooth z hz).continuousAt).mono_left nhdsWithin_le_nhds

lemma Supports.component (h : Supports p u) (i : Fin n) (hx : x ∉ band p) :
    Integrable (fun z => (grad i p z : ℂ) * joint i u (pole R x) z) ∧
      (∫ z, (grad i p z : ℂ) * joint i u (pole R x) z) = part R p u i x := by
  have hc := (monopole_law R).integrable h.finite (h.charges i).1 (h.charges i).2 hx
  have hm := (dipole_law R ⟨_,basis_sph i⟩).integrable h.finite (h.moments i).1
    (h.moments i).2 hx
  simp only [part_eq R hx i]
  exact ⟨hc.add hm,integral_add hc hm⟩

lemma Supports.evaluate (h : Supports p u) (hx : x ∉ band p) :
    Integrable (pairing p u (pole R x)) ∧
      screened R p u x = ∑ i, part R p u i x := by
  let F (i : Fin n) := fun z => (grad i p z : ℂ) * joint i u (pole R x) z
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (F i) := (h.component R i hx).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  change (∫ z, ∑ i, F i z) = _
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ => (h.component R i hx).2

lemma Supports.exterior (h : Supports p u) (i : Fin n) :
    (∀ y ∉ band p, Regular k (part R p u i) y) ∧ Radiates k (part R p u i) := by
  have hc := (monopole_law R).applied h.finite (h.charges i).1 (h.charges i).2
  have hm := (dipole_law R ⟨_,basis_sph i⟩).applied h.finite (h.moments i).1 (h.moments i).2
  exact ⟨fun y hy => (hc.1 y hy).add (hm.1 y hy), hc.2.add hm.2⟩

lemma Supports.agree (h : Supports p u) (hx : x ∉ band p) :
    screened R p u =ᶠ[𝓝 x] fun y => ∑ i, part R p u i y :=
  (h.finite.isClosed.isOpen_compl.eventually_mem hx).mono fun _ hy => (h.evaluate R hy).2

lemma Supports.regular (h : Supports p u) (hx : x ∉ band p) :
    Regular k (screened R p u) x :=
  (Regular.sum (F := part R p u) Finset.univ (fun i _ => (h.exterior R i).1 _ hx)).congr
    (h.agree R hx)

lemma rad_transfer {v : Point n → ℂ} (h : Radiates k v)
    (he : ∀ᶠ x in infinityE n, u =ᶠ[𝓝 x] v) : Radiates k u := by
  refine ⟨?_, h.limit.congr' ?_⟩
  · filter_upwards [h.smooth,he] with x hx hg using hx.congr hg
  filter_upwards [he] with x hg
  rw [rad,rad,D,D,hg.eq_of_nhds,hg.fderiv_eq]

lemma Supports.radiating (h : Supports p u) : Radiates k (screened R p u) :=
  rad_transfer (Radiates.sum (F := part R p u) Finset.univ (fun i _ => (h.exterior R i).2))
    ((off_compact h.finite).mono fun _ hx => h.agree R hx)

lemma radiating_mul {v : Point n → ℂ} (h : Radiates k v) (a : ℂ) :
    Radiates k (fun x => a * v x) :=
  ⟨h.smooth.mono fun _ hx => hx.mul a,
    Emits.mul (x := id) (F := fun _ => v) h.limit h.smooth a⟩
end Cavity
end Passive
end
