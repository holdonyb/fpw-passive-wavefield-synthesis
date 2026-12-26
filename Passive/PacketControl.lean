import Passive.InnerPacket

/-! Both packet replacement and remote realization hold for every fixed inner array. -/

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
variable {F v : Point n → ℂ} {W : Beam A k} {m : ℕ}

lemma packet_form (P : WavePacket n) (k : ℝ) (hd : dot d d = 1) :
    ∃ Q : WavePacket n, Runge.packet Q k = (P.output k d 0).value := by
  let Q : WavePacket n :=
    { count := P.count+1
      amplitude := Fin.cons 1 P.amplitude
      direction := Fin.cons d P.direction
      unit := by
        intro i
        cases i using Fin.cases with
        | zero => simpa using hd
        | succ i => simpa using P.unit i }
  refine ⟨Q,?_⟩
  funext x
  simp [Runge.packet,Q,Fin.sum_univ_succ,WavePacket.output]

/-- The same local background may be replaced by a packet, without changing
the sound-soft array or requiring any derivative bound at its boundary. -/
theorem inner_packet (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (m : ℕ) (hK : IsCompact K) (hc : A.config.clearance K b)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hc2 : ContDiffOn ℝ 2 v U) (hcm : ContDiffOn ℝ m v U) (hv : HelmholtzEquation k v U)
    (T : HelmholtzTarget n 2 k) (hKT : K ⊆ T.carrier) (hf : Fits A T.carrier)
    (heq : ∀ x ∈ U, v x = T.field x + W.f x) (hF : Cancels T.field W)
    (he : 0 < ε) :
    ∃ P : WavePacket n, CmError K (⟨within P (scattered A hn hk P)⟩ : JetField n m) ⟨v⟩ ε := by
  have hz : K ⊆ A.zone := A.exteriorConfig ▸ clearance_in_exterior hc
  obtain ⟨L,_,hi',hg⟩ := local_packets hn hk hd T
  obtain ⟨ρ,hρ,h⟩ := hK.exists_cthickening_subset_open
    ((hU.inter A.zoneOpen).inter isOpen_interior)
    (subset_inter (subset_inter hKU hz) (hKT.trans hi'))
  let J := cthickening ρ K
  have hi : K ⊆ interior J := (self_subset_thickening hρ _).trans
    (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)
  have hs : interior J ⊆ U := fun _ hx => (h (interior_subset hx)).1.1
  have hy : J ⊆ A.zone := fun _ hx => (h hx).1.2
  have hy' := interior_subset.trans hy
  obtain ⟨δ,hδ,hc'⟩ := Conservation.interior_control hn hk m hK isOpen_interior hi he
  obtain ⟨M,hM,hp⟩ := packet_close hn hk hK.cthickening hy
    (fun _ hx => interior_subset (h hx).2) (fun i u => interior_subset (hi' (hf i u))) hF
  let e := (δ/2)/M
  have he' : 0 < e := by unfold e; positivity
  obtain ⟨Q,hQ⟩ := hg _ he'
  obtain ⟨P,hP⟩ := packet_form Q k hd
  let Z := scattered A hn hk P
  refine ⟨P,hc' _ _ ((within_smooth (q := 2) P Z (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).mono hy')
    ((within_smooth (q := m) P Z (WithTop.coe_le_coe.mpr le_top)).mono hy')
    (fun _ hx => (within_regular P Z (hy' hx)).pde) (hc2.mono hs) (hcm.mono hs)
    (fun x hx => hv x (hs hx)) (fun x hx => ?_)⟩
  rw [heq x (hs hx)]
  refine lt_of_le_of_lt (hp _ he' P (by rw [hP]; exact hQ) x (interior_subset hx)) ?_
  unfold e
  rw [mul_div_cancel₀ _ hM.ne']
  exact half_lt_self hδ

theorem realize_packet (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (m : ℕ) (hK : IsCompact K) (hc : A.config.clearance K b)
    (P : WavePacket n) (hW : Cancels (Runge.packet P k) W)
    (R : ℝ) (he : 0 < ε) :
    ∃ w : SynthesisWitness n m k d K ⟨within P W⟩ ε b, Extends A R w.problem.configuration := by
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
  have ht : Distant k d L (Runge.packet P k) := by
    refine distant_of_packets hn hk hd (isCompact_closedBall _ _) (fun e he' => ?_)
    refine ⟨Runge.withIncident P ⟨d,hd⟩,fun x _ => ?_⟩
    rw [Runge.withIncident_eq P k ⟨d,hd⟩]
    simpa using he'.le
  exact realize_inner hn hk hd m hK hc A.zoneOpen hz hi hf
    (within_smooth P W (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (within_smooth P W (WithTop.coe_le_coe.mpr le_top))
    (fun _ hx => (within_regular P W hx).pde) (fun _ _ => rfl) hW ht R he
end Cavity
end Passive
end
