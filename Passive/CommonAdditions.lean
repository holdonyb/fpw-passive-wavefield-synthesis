import Passive.EqualCoupling
import Passive.CommonSynthesis

/-! Every fixed-clearance approximation can use any prescribed positive radius in all of its remote layers. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Equal
open Physical Physical.Layer Size
variable {n : ℕ} {k : ℝ}

open Cavity
variable {A : Rig n} {b ε : ℝ} {m : ℕ} {d : Point n} {K : Set (Point n)}
variable {W : Beam A k} {v : Point n → ℂ} {g : JetField n m}

theorem with_inner (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (m : ℕ) (hK : IsCompact K) (hc : A.config.clearance K b)
    (P : WavePacket n) (hW : Cancels (Runge.packet P k) W)
    (he : 0 < ε) :
    ∀ u : ℝ, 0 < u → ∀ R : ℝ,
    ∃ w : SynthesisWitness n m k d K ⟨within P W⟩ ε b, Adds A u R w.problem.configuration := by
  have hz : K ⊆ A.zone := A.exteriorConfig ▸ clearance_in_exterior hc
  obtain ⟨a,_,ha⟩ := A.enclosure
  obtain ⟨c,_,hc'⟩ := ebound hK
  let L := closedBall (0 : Point n) (max a c + 1)
  have hi : K ⊆ interior L := by
    refine Subset.trans (b := ball (0:Point n) (max a c + 1)) ?_
      (interior_maximal ball_subset_closedBall isOpen_ball)
    intro x hx
    rw [mem_ball,dist_zero_right]
    linarith [norm_le_e x,hc' x hx,le_max_right a c]
  have hf : Fits A L := by
    intro i u
    unfold L
    rw [mem_closedBall,dist_zero_right]
    exact (norm_le_e _).trans (((rimBound _ u).trans (ha i)).trans (by linarith [le_max_left a c]))
  have ht : RemoteCommon k d L (Runge.packet P k) := by
    refine remote_of_packets hn hk hd (isCompact_closedBall _ _) (fun e he' => ?_)
    refine ⟨Runge.withIncident P ⟨d,hd⟩,fun x _ => ?_⟩
    rw [Runge.withIncident_eq P k ⟨d,hd⟩]
    simpa using he'.le
  obtain ⟨ρ,hρ,h⟩ := hK.exists_cthickening_subset_open
    (A.zoneOpen.inter isOpen_interior)
    (subset_inter hz hi)
  let J := cthickening ρ K
  have hi : K ⊆ interior J := (self_subset_thickening hρ _).trans
    (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)
  have hs : interior J ⊆ A.zone := fun _ hx => (h (interior_subset hx)).1
  obtain ⟨δ,hδ,hc'⟩ := Conservation.interior_control hn hk m hK isOpen_interior hi he
  intro u hu R
  obtain ⟨T,s,G,ha,hb,hj,hg⟩ := common_coupling hn hk hc (hi.trans interior_subset) hK.cthickening
    (fun _ hx => (h hx).1) (fun _ hx => interior_subset (h hx).2) hf hW ht hδ u hu R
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
      (fun x hx => Finish.total_pde L' hd x (hy hx)) ((within_smooth P W
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).mono hs)
      ((within_smooth P W (WithTop.coe_le_coe.mpr le_top)).mono hs)
      (fun x hx => (within_regular P W (hs hx)).pde) (fun x hx => ?_)
    exact hg _ (interior_subset hx)

theorem from_local (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1) (m : ℕ) (hK : IsCompact K)
    (ha : Permitted K b A) (L : Local k K A v) (he : 0 < ε) :
    ∀ u : ℝ, 0 < u → ∀ R : ℝ,
      ∃ w : SynthesisWitness n m k d K ⟨v⟩ ε b, Adds A u R w.problem.configuration := by
  obtain ⟨P,W,hw,hv⟩ := scatter_local hn hk m hK ha L (half_pos he)
  intro u hu R
  obtain ⟨w,h⟩ := with_inner hn hk hd m hK ha.1 P hw (half_pos he) u hu R
  exact ⟨⟨w.problem,w.fixed_incident,w.witness.solution,w.witness.clearance,w.witness.regularity,
    by simpa only [add_halves] using cm_error_triangle w.witness.approximation hv⟩,h⟩

/-- At a fixed clearance even on arbitrary compacta one may choose any
positive common radius for the added far balls. Inner radii need
not be equal. -/
theorem common_additions (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1) (hK : IsCompact K) :
    Closure.AtClearance k d K g b ↔
    ∀ ε : ℝ, 0 < ε → ∃ A : Rig n, Permitted K b A ∧
      ∀ a : ℝ, 0 < a → ∀ R : ℝ,
        ∃ w : SynthesisWitness n m k d K g ε b, Adds A a R w.problem.configuration := by
  constructor
  · intro h ε he
    obtain ⟨A,P,W,ha,hw,hv⟩ := (fixed_clearance hn hk hd hK).2.mp h _ (half_pos he)
    refine ⟨A,ha,?_⟩
    intro u hu R
    obtain ⟨w,h⟩ := with_inner hn hk hd m hK ha.1 P hw (half_pos he) u hu R
    exact ⟨⟨w.problem,w.fixed_incident,w.witness.solution,w.witness.clearance,w.witness.regularity,
      by simpa only [add_halves] using cm_error_triangle w.witness.approximation hv⟩,h⟩
  · intro h ε he
    obtain ⟨_,_,ht⟩ := h ε he
    obtain ⟨w,_⟩ := ht 1 zero_lt_one 0
    exact ⟨w⟩
end Equal
end Passive
end
