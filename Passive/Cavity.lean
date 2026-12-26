import Passive.SplitLocal

/-! Exact closure at a prescribed positive clearance. The incident direction drops out. -/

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
variable {A : Rig n} {K : Set (Point n)} {b ε : ℝ} {d d' : Point n}
  {v : Point n → ℂ} {m : ℕ}

theorem scatter_local (hn : 2 ≤ n) (hk : 0 < k) (m : ℕ) (hK : IsCompact K)
    (ha : Permitted K b A) (L : Local k K A v) (he : 0 < ε) :
    ∃ (P : WavePacket n) (W : Beam A k), Cancels (Runge.packet P k) W ∧
      CmError K (⟨within P W⟩ : JetField n m) ⟨v⟩ ε := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · let P : WavePacket n := ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i⟩
    exact ⟨P,scattered A hn hk P,scat_edge hn hk P,he,fun _ _ hx => hx.elim⟩
  obtain ⟨S⟩ := split_local hn hk hK ha L
  have hc : ContDiffOn ℝ 2 S.F S.U := fun _ hx => (Outer.twice (S.free _ hx)).contDiffWithinAt
  let T : HelmholtzTarget n 2 k := {
    carrier := filled K
    neighborhood := S.U
    field := S.F
    carrier_nonempty := hne.mono (subset_filled K)
    carrier_compact := compact_filled hn hK
    carrier_subset_neighborhood := S.surrounding
    neighborhood_open := S.opened
    field_smooth := hc
    jet_smooth := by simpa using hc
    complement_connected := connected_filled hn hK
    helmholtz := fun _ hx => (S.free _ hx).pde }
  let U := L.U ∩ S.U ∩ A.zone
  have hz : K ⊆ A.zone := A.exteriorConfig ▸ clearance_in_exterior ha.1
  have hU : IsOpen U := (L.opened.inter S.opened).inter A.zoneOpen
  have hi : K ⊆ U := subset_inter
    ((subset_filled K).trans (subset_inter L.surrounding S.surrounding)) hz
  have hu : U ⊆ L.U ∩ A.zone := fun _ h => ⟨h.1.1,h.2⟩
  have h1 := L.two.mono hu
  have h2 : HelmholtzEquation k v U := fun _ hx => L.pde _ (hu hx)
  have h3 : ContDiffOn ℝ m v U := (local_smooth hn hk hU h1 h2).of_le
    (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨P,hP⟩ := inner_packet hn hk (Interior.axis hn).property m hK ha.1 hU hi h1 h3 h2
    T (subset_filled K) ha.fits (fun x hx => S.agrees x ⟨hx.1.2,hx.2⟩) S.cancels he
  exact ⟨P,scattered A hn hk P,scat_edge hn hk _,hP⟩

/-- Retain the exact inner list and add only balls farther out than requested. -/
theorem realize_local (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (m : ℕ) (hK : IsCompact K) (ha : Permitted K b A) (L : Local k K A v)
    (R : ℝ) (he : 0 < ε) :
    ∃ w : SynthesisWitness n m k d K ⟨v⟩ ε b, Extends A R w.problem.configuration := by
  obtain ⟨P,W,hw,hv⟩ := scatter_local hn hk m hK ha L (half_pos he)
  obtain ⟨w,h⟩ := realize_packet hn hk hd m hK ha.1 P hw R (half_pos he)
  exact ⟨⟨w.problem,w.fixed_incident,w.witness.solution,w.witness.clearance,w.witness.regularity,
    by simpa only [add_halves] using cm_error_triangle w.witness.approximation hv⟩,h⟩

variable {g : JetField n m}

theorem inner_iff_local (hn : 2 ≤ n) (hk : 0 < k) (hK : IsCompact K) :
    ByInner k K g b ↔ ByLocal k K g b := by
  refine ⟨local_of_inner,fun h e he => ?_⟩
  obtain ⟨A,w,ha,⟨L⟩,hw⟩ := h _ (half_pos he)
  obtain ⟨P,W,hw',hv⟩ := scatter_local hn hk m hK ha L (half_pos he)
  exact ⟨A,P,W,ha,hw',by simpa only [add_halves] using cm_error_triangle hv hw⟩

/-- Fixed-clearance closure on every compact set, including the empty set.
Each tolerance may use a different set of inner balls. -/
theorem fixed_clearance (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hK : IsCompact K) :
    (Closure.AtClearance k d K g b ↔ ByLocal k K g b) ∧
    (Closure.AtClearance k d K g b ↔ ByInner k K g b) := by
  have h₁ : Closure.AtClearance k d K g b ↔ ByInner k K g b :=
    ⟨fun h => (inner_iff_local hn hk hK).mpr (local_of_actual h),actual_of_inner hn hk hd hK⟩
  exact ⟨h₁.trans (inner_iff_local hn hk hK),h₁⟩

theorem direction_free (hn : 2 ≤ n) (hk : 0 < k)
    (hd : dot d d = 1) (hd' : dot d' d' = 1) (hK : IsCompact K) :
    Closure.AtClearance k d K g b ↔ Closure.AtClearance k d' K g b :=
  (fixed_clearance hn hk hd hK).1.trans (fixed_clearance hn hk hd' hK).1.symm
end Cavity
end Passive
end
