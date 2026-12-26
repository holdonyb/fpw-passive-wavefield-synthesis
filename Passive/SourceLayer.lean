import Passive.CompactLayer
import Passive.FluxGap

/-! Monopoles and directional dipoles on a compact volume source. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Cavity
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

variable {J : Set (Point n)} {x : Point n} {φ : Point n → ℂ}

def LayerLaw (k : ℝ) (f : Point n × Point n → ℂ) :=
  (∀ x z, x ≠ z → ContDiffAt ℝ ∞ f (x,z)) ∧
  (∀ x z, x ≠ z → Regular k (fun y => f (y,z)) x) ∧
  ∀ (D : Set (Point n)), IsCompact D →
    Emits k (Prod.fst : Point n × D → Point n) (fun p y => f (y,p.2.val))
      (comap (fun p : Point n × D => euclidean p.1) atTop)

def potential (F : Point n × Point n → ℂ) (φ : Point n → ℂ) (y : Point n) : ℂ :=
  ∫ z, φ z * F (y,z)

lemma finite_restriction (hJ : IsCompact J) :
    IsFiniteMeasure (Measure.comap (Subtype.val : J → Point n) volume) := by
  constructor
  rw [(MeasurableEmbedding.subtype_coe hJ.measurableSet).comap_apply,image_univ,Subtype.range_val]
  exact hJ.measure_lt_top

lemma off_compact (hJ : IsCompact J) : ∀ᶠ y in infinityE n, y ∈ Jᶜ := by
  obtain ⟨B,_,hb⟩ := ebound hJ
  filter_upwards [goFar.eventually (eventually_gt_atTop B)] with x hx
  exact fun hy => (hb x hy).not_gt hx

lemma LayerLaw.applied {F : Point n × Point n → ℂ} (hl : LayerLaw k F)
    (hJ : IsCompact J) (hc : ContinuousOn φ J) (hs : ∀ z ∉ J, φ z = 0) :
    (∀ y ∉ J, Regular k (potential F φ) y) ∧ Radiates k (potential F φ) := by
  letI := isCompact_iff_compactSpace.mp hJ
  let μ := Measure.comap (Subtype.val : J → Point n) volume
  letI : IsFiniteMeasure μ := finite_restriction hJ
  let d : C(J,ℂ) := ⟨_,continuousOn_iff_continuous_restrict.mp hc⟩
  have eq : potential F φ = layerIntegral μ d F := by
    funext y
    change (∫ z, φ z * F (y,z)) = ∫ z : J, φ z.val * F (y,z.val) ∂μ
    rw [integral_subtype_comap hJ.measurableSet (fun z => φ z * F (y,z))]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [hs z hz]).symm
  have hf : CompactFamily J F Jᶜ := fun y hy z => hl.1 y _ (fun h => hy (h.symm ▸ z.property))
  have hr (y : Point n) (hy : y ∈ Jᶜ) (z : J) : Regular k (fun w => F (w,z.val)) y :=
    hl.2.1 y _ (fun h => hy (h.symm ▸ z.property))
  rw [eq]
  have ho := hJ.isClosed.isOpen_compl
  exact ⟨fun y hy => hf.reg μ d ho hy (hr _ hy),
    hf.radiates μ d ho (off_compact hJ) hr (hl.2.2 _ hJ)⟩

variable (R : Radial n k)

def monopole (p : Point n × Point n) := pole R p.2 p.1
def dipole (v : Point n) (p : Point n × Point n) := D v (pole R p.2) p.1

lemma monopole_law : LayerLaw k (monopole R) := by
  refine ⟨fun x z hx => ?_,fun x z hx => pole_regular R (epos (sub_ne_zero.mpr hx)),?_⟩
  · let δ := fun p : Point n × Point n => p.1 - p.2
    have hd : ContDiff ℝ ∞ δ := by unfold δ; fun_prop
    have hp : 0 < euclidean (δ (x,z)) := epos (sub_ne_zero.mpr hx)
    exact (fsmooth R hp).comp (x,z) ((eSmooth hp).comp (x,z) hd.contDiffAt)
  intro D hD
  obtain ⟨B,_,h⟩ := ebound hD
  exact emitsPole R (z := fun p : Point n × D => p.2.val) tendsto_comap
    (Eventually.of_forall fun p => h _ p.2.property)

lemma dipole_law (u : Sph n) : LayerLaw k (dipole R u.val) := by
  refine ⟨fun x z hx => ?_,fun x z hx => dip_regular R (epos (sub_ne_zero.mpr hx)) u.val,?_⟩
  · let δ := fun p : Point n × Point n => p.1 - p.2
    have hd : ContDiff ℝ ∞ δ := by unfold δ; fun_prop
    have hp : 0 < euclidean (δ (x,z)) := epos (sub_ne_zero.mpr hx)
    have he := (eSmooth hp).comp (f := δ) (x,z) hd.contDiffAt
    have hq : ContDiffAt ℝ ∞ (ray ∘ δ) (x,z) := (he.inv hp.ne').smul hd.contDiffAt
    have hv := smDot hq (contDiffAt_const (c := u.val))
    have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp (x,z) hv
    apply (hc.mul ((dfsmooth R hp).comp (x,z) he)).congr_of_eventuallyEq
    filter_upwards [he.continuousAt.eventually (lt_mem_nhds hp)] with t ht using
      pole_d R (x := t.1) (z := t.2) ht u.val
  intro D hD
  obtain ⟨B,_,h⟩ := ebound hD
  exact emitsDip R (z := fun p : Point n × D => p.2.val) (fun _ => u) tendsto_comap
    (Eventually.of_forall fun p => h _ p.2.property)

lemma basis_sph (i : Fin n) : dot (Runge.unitAxis i) (Runge.unitAxis i) = 1 := by
  simp [dot,Runge.unitAxis,Pi.single_apply]

lemma opposite {z : Point n} (h : z ≠ x) (v : Point n) :
    D v (pole R x) z = -dipole R v (x,z) := by
  have h₀ : 0 < euclidean (z-x) := epos (sub_ne_zero.mpr h)
  have h₁ : 0 < euclidean (x-z) := epos (sub_ne_zero.mpr h.symm)
  have h₂ : ray (z-x) = -ray (x-z) := by
    unfold ray
    rw [ecomm z x,← neg_sub x z,smul_neg]
  rw [pole_d R h₀,dipole,pole_d R h₁,h₂,ecomm z x]
  simp [dot,Finset.sum_neg_distrib]

lemma LayerLaw.integrable {F : Point n × Point n → ℂ} (hl : LayerLaw k F)
    (hJ : IsCompact J) (hc : ContinuousOn φ J) (hs : ∀ z ∉ J, φ z = 0) (hx : x ∉ J) :
    Integrable (fun z => φ z * F (x,z)) := by
  have hi : IntegrableOn (fun z => φ z * F (x,z)) J := by
    apply ContinuousOn.integrableOn_compact hJ
    apply hc.mul
    intro z hz
    exact ((hl.1 x z (fun h => hx (h.symm ▸ hz))).continuousAt.comp
      (f := fun w => (x,w)) (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have he : J.indicator (fun z => φ z * F (x,z)) = (fun z => φ z * F (x,z)) := by
    funext z
    by_cases hz : z ∈ J
    · rw [indicator_of_mem hz]
    simp [hz,hs z hz]
  exact he ▸ hi.integrable_indicator hJ.measurableSet
end Cavity
end Passive
end
