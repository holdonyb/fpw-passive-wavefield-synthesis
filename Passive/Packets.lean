import Passive.Annihilator
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Separation and extraction of finite real unit-direction wave packets. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
namespace Passive
namespace Runge
variable {n : ℕ} {K : Set (Point n)} [CompactSpace K] {k : ℝ}
open Complex (I)

variable {f : Point n → ℂ} {j : Fin n}

/-- Separate a point from a closed subspace by applying the normed-space
Hahn–Banach theorem in the quotient. -/
theorem closure_of_annihilation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Submodule ℂ E) (x : E)
    (h : ∀ L : E →L[ℂ] ℂ, (∀ y ∈ S, L y = 0) → L x = 0) :
    x ∈ closure (S : Set E) := by
  let T := S.topologicalClosure
  letI : IsClosed (T : Set E) := S.isClosed_topologicalClosure
  let q : E →L[ℂ] E ⧸ T := ⟨T.mkQ,T.continuous_mkQ⟩
  have hq (y : E) : q y = 0 ↔ y ∈ closure (S : Set E) := by
    rw [← S.topologicalClosure_coe]
    exact Submodule.Quotient.mk_eq_zero T
  obtain ⟨g,_,hg⟩ := exists_dual_vector'' ℂ (q x)
  have hv := h (g.comp q) (fun y hy => by
    rw [ContinuousLinearMap.comp_apply, (hq y).mpr (subset_closure hy), map_zero])
  rw [ContinuousLinearMap.comp_apply,hg] at hv
  exact (hq x).mp (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hv))

abbrev Direction (n : ℕ) := {d : Point n // dot d d = 1}

def atom (K : Set (Point n)) [CompactSpace K] (k : ℝ) (d : Direction n) : C(K,ℂ) :=
  charFun K (embed (k • d.val))

theorem atom_apply (k : ℝ) (d : Direction n) (x : K) :
    atom K k d x = planeWave k d.val x.val := by
  rw [atom, charFun_apply, pair_embed, dot_smul, Complex.ofReal_mul, planeWave]

theorem value_closure (K : Set (Point n)) [CompactSpace K] (hk : 0 < k)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hv : Visible K (tsupport (HelmholtzOperator k f)) j) :
    restriction K f hf.continuous ∈
      closure (Submodule.span ℂ (range (atom K k)) : Set C(K, ℂ)) := by
  apply closure_of_annihilation
  intro L hL
  apply KillsSphere.annihilate (L := L) _ hk hf hc hv
  intro ξ hξ
  let d : Direction n := ⟨k⁻¹ • ξ, by
    rw [dot_scale, hξ, ← mul_pow, inv_mul_cancel₀ hk.ne', one_pow]⟩
  have h := hL (atom K k d) (Submodule.subset_span (mem_range_self d))
  change L (charFun K (embed (k • k⁻¹ • ξ))) = 0 at h
  rw [smul_inv_smul₀ hk.ne'] at h
  exact h


def packet (A : WavePacket n) (k : ℝ) (x : Point n) : ℂ :=
  ∑ i, A.amplitude i * planeWave k (A.direction i) x

theorem span_packet {u : C(K, ℂ)} (hu : u ∈ Submodule.span ℂ (range (atom K k))) :
    ∃ A : WavePacket n, ∀ x : K, packet A k x.val = u x := by
  classical
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
  let ι := ↥c.support
  let e := (Fintype.equivFin ι).symm
  let A : WavePacket n := ⟨Fintype.card ι,fun i => c (e i).val,fun i => (e i).val.val,
    fun i => (e i).val.property⟩
  refine ⟨A, fun x => ?_⟩
  have he : (∑ i : ι, c i.val • atom K k i.val) = u := by
    rw [← hc]
    exact (Finset.sum_subtype c.support (p := fun i => i ∈ c.support)
      (fun _ => Iff.rfl) (fun i => c i • atom K k i)).symm
  rw [← he, ContinuousMap.sum_apply]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, atom_apply]
  exact e.sum_comp (fun i : ι => c i.val * planeWave k i.val.val x.val)

theorem packet_values (K : Set (Point n)) [CompactSpace K] (hk : 0 < k)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hv : Visible K (tsupport (HelmholtzOperator k f)) j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : WavePacket n, ∀ x ∈ K, ‖packet A k x - f x‖ < ε := by
  obtain ⟨u,hu,he⟩ := Metric.mem_closure_iff.mp (value_closure K hk hf hc hv) ε hε
  obtain ⟨A,hA⟩ := span_packet hu
  refine ⟨A, fun x hx => ?_⟩
  rw [dist_comm, dist_eq_norm] at he
  have h := ((u - restriction K f hf.continuous).norm_coe_le_norm ⟨x,hx⟩).trans_lt he
  change ‖u ⟨x,hx⟩ - f x‖ < ε at h
  rw [← hA] at h
  exact h

/-- An arbitrary finite sum is representable with the convention of a
specified incident coefficient, before the physical realization step. -/
def withIncident (A : WavePacket n) (d : Direction n) : WavePacket n where
  count := A.count+1
  amplitude := Fin.cons (-1) A.amplitude
  direction := Fin.cons d.val A.direction
  unit := by
    intro i
    cases i using Fin.cases with
    | zero => simpa using d.property
    | succ i => simpa using A.unit i

theorem withIncident_eq (A : WavePacket n) (k : ℝ) (d : Direction n) (m : ℕ) :
    ((withIncident A d).output k d.val m).value = packet A k := by
  funext x
  change planeWave k d.val x +
    (∑ i : Fin (A.count+1), Fin.cons (α := fun _ : Fin (A.count+1) => ℂ) (-1) A.amplitude i *
      planeWave k (Fin.cons (α := fun _ : Fin (A.count+1) => Point n) d.val A.direction i) x) = packet A k x
  rw [Fin.sum_univ_succ]
  simp [packet]

end Runge
end Passive
end
