import Passive.Coupled
import Passive.FluxGap

/-! Recover all jets using interior control, preserving the inner list. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Cavity
open Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

variable {A : Rig n} {b ε : ℝ} {d : Point n} {K U L : Set (Point n)}
variable {F v : Point n → ℂ} {W : Beam A k}

/-- A robust local conclusion. Only the incident background needs to be remotely
approximable. The entire inner configuration survives, even at eigenfrequencies. -/
theorem realize_inner (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (m : ℕ) (hK : IsCompact K) (hc : A.config.clearance K b)
    (hU : IsOpen U) (hKU : K ⊆ U) (hL : K ⊆ interior L) (hf : Fits A L)
    (hc2 : ContDiffOn ℝ 2 v U) (hcm : ContDiffOn ℝ m v U) (hv : HelmholtzEquation k v U)
    (heq : ∀ x ∈ U, v x = F x + W.f x) (hF : Cancels F W) (ht : Distant k d L F)
    (R : ℝ) (he : 0 < ε) :
    ∃ w : SynthesisWitness n m k d K ⟨v⟩ ε b, Extends A R w.problem.configuration := by
  have hz : K ⊆ A.zone := A.exteriorConfig ▸ clearance_in_exterior hc
  obtain ⟨ρ,hρ,h⟩ := hK.exists_cthickening_subset_open
    ((hU.inter A.zoneOpen).inter isOpen_interior)
    (subset_inter (subset_inter hKU hz) hL)
  let J := cthickening ρ K
  have hi : K ⊆ interior J := (self_subset_thickening hρ _).trans
    (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)
  have hs : interior J ⊆ U := fun _ hx => (h (interior_subset hx)).1.1
  obtain ⟨δ,hδ,hc'⟩ := Conservation.interior_control hn hk m hK isOpen_interior hi he
  obtain ⟨T,s,G,ha,hb,hj,hg⟩ := coupled hn hk hc (hi.trans interior_subset) hK.cthickening
    (fun _ hx => (h hx).1.2) (fun _ hx => interior_subset (h hx).2) hf hF ht R hδ
  let L' := driver G.union hn hk
  let H := Finish.solution L' hk hd (driver_exact _ _ _)
  have hy : interior J ⊆ G.union.zone := interior_subset.trans hj
  have h2 : ContDiffOn ℝ 2 (Finish.total L' d) G.union.zone := by
    simpa using Finish.total_smooth L' hd 2
  refine ⟨⟨Finish.problem G.union hk hd,⟨rfl,rfl⟩,H,hb,?_,?_⟩,ha⟩
  · change ContDiffOn ℝ m (Finish.total L' d) (exterior G.union.config)
    rw [G.union.exteriorConfig]
    exact Finish.total_smooth _ hd m
  · refine hc' _ _ (h2.mono hy) ((Finish.total_smooth L' hd m).mono hy)
      (fun x hx => Finish.total_pde L' hd x (hy hx)) (hc2.mono hs) (hcm.mono hs)
      (fun x hx => hv x (hs hx)) (fun x hx => ?_)
    rw [heq x (hs hx)]
    exact hg _ (interior_subset hx)
end Cavity
end Passive
end
