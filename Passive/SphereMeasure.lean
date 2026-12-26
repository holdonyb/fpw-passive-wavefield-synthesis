import Passive.PhysData
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}

namespace Spherical
open scoped Pointwise RealInnerProductSpace

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Sphere (n : ℕ) := ↥(sphere (0 : Space n) (1 : ℝ))

def embed (x : Point n) : Space n := WithLp.toLp 2 x

@[simp] theorem embed_apply (x : Point n) (i : Fin n) : embed x i = x i := rfl

theorem embed_continuous : Continuous (embed (n := n)) :=
  PiLp.continuous_toLp 2 _

theorem norm_embed_sq (x : Point n) : ‖embed x‖^2 = dot x x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [embed, dot, ← sq]

theorem norm_embed (x : Point n) : ‖embed x‖ = euclidean x := by
  rw [euclidean, ← norm_embed_sq, Real.sqrt_sq (norm_nonneg _)]

theorem inner_embed (x y : Point n) : ⟪embed x, embed y⟫ = dot x y := by
  simp [PiLp.inner_apply, embed, dot, mul_comm]

theorem sph_unit (u : Sph n) : euclidean u.val = 1 := by
  simp [euclidean, u.property]

def asPoint (u : Sphere n) : Sph n :=
  ⟨u.val.ofLp, by
    rw [← norm_embed_sq]
    change ‖u.val‖^2 = 1
    rw [mem_sphere_zero_iff_norm.mp u.property, one_pow]⟩

theorem asPoint_continuous : Continuous (asPoint (n := n)) :=
  ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).subtype_mk _

def isoSphere (L : Space n ≃ₗᵢ[ℝ] Space n) (u : Sphere n) : Sphere n :=
  ⟨L u.val, by
    rw [mem_sphere_zero_iff_norm, L.norm_map]
    exact mem_sphere_zero_iff_norm.mp u.property⟩

theorem isoSphere_continuous (L : Space n ≃ₗᵢ[ℝ] Space n) :
    Continuous (isoSphere L) :=
  (L.continuous.comp continuous_subtype_val).subtype_mk _

def raw (n : ℕ) : Measure (Sphere n) := (volume : Measure (Space n)).toSphere

theorem raw_invariant (L : Space n ≃ₗᵢ[ℝ] Space n) :
    Measure.map (isoSphere L) (raw n) = raw n := by
  ext s hs
  have h := (isoSphere_continuous L).measurable
  rw [Measure.map_apply h hs, raw, Measure.toSphere_apply' _ (h hs),
      Measure.toSphere_apply' _ hs]
  congr 1
  rw [← L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding
      (Ioo (0:ℝ) 1 • (Subtype.val '' s))]
  congr 1
  ext x
  constructor
  · intro hx
    rcases Set.mem_smul.mp hx with ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
    change L (r • u.val) ∈ Ioo (0:ℝ) 1 • (Subtype.val '' s)
    rw [map_smul]
    exact Set.mem_smul.mpr ⟨r, hr, (isoSphere L u).val, ⟨_, hu, rfl⟩, rfl⟩
  · intro hx
    rcases Set.mem_smul.mp hx with ⟨r, hr, y, ⟨u, hu, rfl⟩, he⟩
    refine Set.mem_smul.mpr ⟨r, hr, (isoSphere L.symm u).val, ⟨_, ?_, rfl⟩, ?_⟩
    · change isoSphere L (isoSphere L.symm u) ∈ s
      have heq : isoSphere L (isoSphere L.symm u) = u := Subtype.ext (L.apply_symm_apply _)
      rwa [heq]
    · apply L.injective
      change L (r • L.symm u.val) = L x
      rw [map_smul, L.apply_symm_apply]
      exact he

def normalized (n : ℕ) : Measure (Sphere n) := (raw n univ)⁻¹ • raw n

def uniform (n : ℕ) : Measure (Sph n) := (normalized n).map asPoint

theorem uniform_prob (hn : 2 ≤ n) : IsProbabilityMeasure (uniform n) := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : IsProbabilityMeasure (normalized n) := by
    constructor
    rw [normalized, Measure.smul_apply, smul_eq_mul]
    apply ENNReal.inv_mul_cancel
    · rw [Ne, Measure.measure_univ_eq_zero]
      exact Measure.toSphere_ne_zero _
    · unfold raw
      exact measure_ne_top _ _
  exact Measure.isProbabilityMeasure_map asPoint_continuous.measurable.aemeasurable

def asSphere (u : Sph n) : Sphere n :=
  ⟨embed u.val, mem_sphere_zero_iff_norm.mpr ((norm_embed _).trans (sph_unit _))⟩

theorem asSphere_continuous : Continuous (asSphere (n := n)) :=
  (embed_continuous.comp continuous_subtype_val).subtype_mk _

theorem compact : CompactSpace (Sph n) := by
  have h : Function.Surjective (asPoint (n := n)) := fun u => ⟨asSphere u, rfl⟩
  rw [← isCompact_univ_iff, ← h.range_eq]
  exact isCompact_range asPoint_continuous

def reflect (x : Point n) (u : Sph n) : Sph n :=
  asPoint (isoSphere (ℝ ∙ embed x).reflection (asSphere u))

theorem reflect_continuous (x : Point n) : Continuous (reflect x) :=
  asPoint_continuous.comp ((isoSphere_continuous _).comp asSphere_continuous)

theorem reflect_coord (x : Point n) (u : Sph n) (i : Fin n) :
    (reflect x u).val i = 2 * (dot x u.val / dot x x) * x i - u.val i := by
  change ((ℝ ∙ embed x).reflection (embed u.val)) i = _
  rw [Submodule.reflection_singleton_apply, inner_embed]
  change (2 : ℕ) • (dot x u.val / ‖embed x‖^2 * x i) - u.val i = _
  rw [norm_embed_sq, two_smul]
  ring

theorem reflect_invariant (x : Point n) :
    Measure.map (reflect x) (uniform n) = uniform n := by
  let L := (ℝ ∙ embed x).reflection
  have h : Measure.map (isoSphere L) (normalized n) = normalized n := by
    rw [normalized, Measure.map_smul, raw_invariant]
  rw [uniform, Measure.map_map (reflect_continuous _).measurable asPoint_continuous.measurable]
  change Measure.map (asPoint ∘ isoSphere L) (normalized n) = _
  rw [← Measure.map_map asPoint_continuous.measurable (isoSphere_continuous L).measurable, h]

theorem integral_reflect (x : Point n) {f : Sph n → ℝ} (hf : Continuous f) :
    (∫ u, f (reflect x u) ∂uniform n) = ∫ u, f u ∂uniform n := by
  rw [← integral_map (reflect_continuous _).measurable.aemeasurable
        hf.aestronglyMeasurable, reflect_invariant]

end Spherical
end Physical
end Passive
end
