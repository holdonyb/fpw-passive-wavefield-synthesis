import Passive.Synthesis

/-! For arbitrary compact sets the closure at sufficiently large clearance is
exactly the closure of finite wave packets, independently of the incident direction. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Closure
open Physical Physical.Layer
variable {n m : ℕ} {k : ℝ} {d : Point n} {K : Set (Point n)}

def ByPackets (k : ℝ) (K : Set (Point n)) (v : JetField n m) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : WavePacket n, CmError K ⟨Runge.packet A k⟩ v ε

def AtClearance (k : ℝ) (d : Point n) (K : Set (Point n)) (v : JetField n m)
    (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Nonempty (SynthesisWitness n m k d K v ε b)

variable {v : JetField n m} {b r ε : ℝ}

lemma restrict {K' : Set (Point n)} (h : K ⊆ K')
    (w : SynthesisWitness n m k d K' v ε b) :
    Nonempty (SynthesisWitness n m k d K v ε b) := by
  let W := w.witness
  exact ⟨⟨w.problem,w.fixed_incident,W.solution,
    ⟨W.clearance.1,fun a ha x hx => W.clearance.2 a ha x (h hx)⟩,W.regularity,
    ⟨W.approximation.1,fun a x hx => W.approximation.2 a x (h hx)⟩⟩⟩

lemma cover (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ K ⊆ closedBall (0:Point n) r := by
  obtain ⟨r,hr,h⟩ := ebound hK
  refine ⟨r,hr,fun x hx => ?_⟩
  rw [mem_closedBall,dist_zero_right]
  exact (norm_le_e x).trans (h x hx)

/-- The packet target can always be synthesized on a ball containing K. -/
theorem realize_packet (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hK : IsCompact K) (A : WavePacket n) (hε : 0 < ε) (hb : 0 < b) :
    Nonempty (SynthesisWitness n m k d K ⟨Runge.packet A k⟩ ε b) := by
  obtain ⟨r,hr,hrK⟩ := cover hK
  let T : HelmholtzTarget n m k := {
    carrier := closedBall 0 r
    neighborhood := univ
    field := Runge.packet A k
    carrier_nonempty := ⟨0,mem_closedBall_self hr.le⟩
    carrier_compact := isCompact_closedBall _ _
    carrier_subset_neighborhood := subset_univ _
    neighborhood_open := isOpen_univ
    field_smooth := (Runge.packet_contDiff _ _ 2).contDiffOn
    jet_smooth := (Runge.packet_contDiff _ _ m).contDiffOn
    complement_connected := Interior.outside_connected hn hr
    helmholtz := Runge.packet_pde _ _ _ }
  obtain ⟨w⟩ := (local_synthesis hn m).2 k hk d hd T ε b hε hb
  exact restrict hrK w

theorem ByPackets.reachable (h : ByPackets k K v)
    (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hK : IsCompact K) (hb : 0 < b) : AtClearance k d K v b := by
  intro ε hε
  obtain ⟨A,hA⟩ := h _ (half_pos hε)
  obtain ⟨w⟩ := realize_packet (m := m) hn hk hd hK A (half_pos hε) hb
  have e := cm_error_triangle w.witness.approximation hA
  rw [add_halves] at e
  exact ⟨⟨w.problem,w.fixed_incident,w.witness.solution,
    w.witness.clearance,w.witness.regularity,e⟩⟩

lemma cover_exterior {c : Configuration n} {x₀ : Point n}
    (hx₀ : x₀ ∈ K) (hb : ∀ y ∈ closedBall (0 : Point n) r, euclidean (x₀-y) ≤ b)
    (hc : c.clearance K b) : closedBall (0:Point n) r ⊆ exterior c := by
  intro y hy hm
  obtain ⟨a,ha,ha'⟩ := mem_iUnion₂.mp hm
  change euclidean (y-a.center) ≤ a.radius at ha'
  linarith [hb y hy,hc.2 a ha x₀ hx₀,etris x₀ y a.center]

/-- A single sufficiently large clearance suffices for the converse.
Only the geometry fixes this threshold. -/
theorem packet_of_far_witness (hn : 2 ≤ n) (hK : IsCompact K) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, b₀ ≤ b → ∀ k : ℝ, 0 < k → ∀ (d : Point n) (m : ℕ)
      (v : JetField n m) (ε : ℝ), 0 < ε → SynthesisWitness n m k d K v (ε/2) b →
      ∃ A : WavePacket n, CmError K ⟨Runge.packet A k⟩ v ε := by
  obtain ⟨r,hr,hrK⟩ := cover hK
  obtain ⟨R,hR,hB⟩ := ebound (isCompact_closedBall (0 : Point n) r)
  refine ⟨R+R,add_pos hR hR,?_⟩
  intro b hb k hk d m v ε hε w
  rcases K.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact ⟨⟨0,Fin.elim0,Fin.elim0,fun j => j.elim0⟩,hε,by simp⟩
  have hdist (y : Point n) (hy : y ∈ closedBall (0:Point n) r) :
      euclidean (x-y) ≤ b := by
    rw [sub_eq_add_neg]
    apply (etri _ _).trans
    rw [eneg]
    exact (add_le_add (hB x (hrK hx)) (hB y hy)).trans hb
  let S := w.witness.solution
  have hf : HelmholtzEquation k S.total (exterior w.problem.configuration) := by
    exact (congrArg (fun a => HelmholtzEquation a S.total
      (exterior w.problem.configuration)) w.fixed_incident.1).mp S.total_helmholtz
  obtain ⟨A,hA⟩ := Interior.to_packet hn hk m hr (exterior_open _)
    (cover_exterior hx hdist w.witness.clearance) S.total S.total_smooth
    w.witness.regularity hf (half_pos hε)
  refine ⟨A,?_⟩
  have hA' : CmError K (⟨Runge.packet A k⟩ : JetField n m) ⟨S.total⟩ (ε/2) :=
    ⟨hA.1,fun a y hy => hA.2 a y (hrK hy)⟩
  simpa only [add_halves] using cm_error_triangle hA' w.witness.approximation

theorem threshold (hn : 2 ≤ n) (hK : IsCompact K) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, b₀ ≤ b → ∀ k : ℝ, 0 < k → ∀ d : Point n, dot d d = 1 →
      ∀ (m : ℕ) (v : JetField n m), AtClearance k d K v b ↔ ByPackets k K v := by
  obtain ⟨b₀,h₀,h⟩ := packet_of_far_witness hn hK
  refine ⟨b₀,h₀,?_⟩
  intro b hb k hk d hd m v
  refine ⟨?_,fun hw => hw.reachable hn hk hd hK (h₀.trans_le hb)⟩
  intro hw ε hε
  obtain ⟨w⟩ := hw _ (half_pos hε)
  exact h b hb k hk d m v ε hε w

theorem uniform_gap (hn : 2 ≤ n) (hk : 0 < k) (hK : IsCompact K)
    (h : ¬ ByPackets k K v) :
    ∃ b₀ ε : ℝ, 0 < b₀ ∧ 0 < ε ∧ ∀ b : ℝ, b₀ ≤ b → ∀ d : Point n,
      ¬ Nonempty (SynthesisWitness n m k d K v ε b) := by
  obtain ⟨b₀,h₀,hw⟩ := packet_of_far_witness hn hK
  unfold ByPackets at h
  push Not at h
  obtain ⟨ε,hε,he⟩ := h
  refine ⟨b₀,ε/2,h₀,half_pos hε,?_⟩
  rintro b hb d ⟨w⟩
  obtain ⟨A,hA⟩ := hw b hb k hk d m v ε hε w
  exact he A hA

theorem all_clearances_iff (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hK : IsCompact K) :
    (∀ b : ℝ, 0 < b → AtClearance k d K v b) ↔ ByPackets k K v := by
  obtain ⟨b,hb,h⟩ := threshold hn hK
  exact ⟨fun hw => (h b le_rfl k hk d hd m v).mp (hw b hb),
    fun hw _ ht => hw.reachable hn hk hd hK ht⟩

end Closure
end Passive
end
