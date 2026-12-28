import Passive.SizeRemote
import Passive.HoleRadius

/-! Physical realization at every positive radius and every prescribed clearance. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Equal
open Physical Physical.Layer Size
variable {n : ℕ} {k : ℝ}

variable {K : Set (Point n)} {m : ℕ} {d : Point n} {v : JetField n m} {a b ε : ℝ}

def SameRadius (c : Configuration n) (a : ℝ) := ∀ p ∈ c.balls, p.radius = a

def Separated (c : Configuration n) (B : ℝ) :=
  ∀ p ∈ c.balls, ∀ q ∈ c.balls, p ≠ q →
    B + p.radius + q.radius < euclidean (p.center - q.center)

lemma Spaced.separated {A : Rig n} (h : Spaced A a b) : Separated A.config b := by
  intro p hp q hq he
  obtain ⟨i,rfl⟩ := A.memConfig.mp hp
  obtain ⟨j,rfl⟩ := A.memConfig.mp hq
  exact h.2 i j (fun e => he (congrArg A.b e))

lemma Common.to_config {A : Rig n} (h : Common A a) : SameRadius A.config a := by
  intro p hp
  obtain ⟨i,rfl⟩ := A.memConfig.mp hp
  exact h i

/-- The common radius may be prescribed first, and arbitrarily large clearance
can then be required. This is the physical input, with the incident wave included. -/
theorem packet (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1) (m : ℕ) (hK : IsCompact K)
    (P : WavePacket n) (hε : 0 < ε) :
    ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b →
      ∃ w : SynthesisWitness n m k d K (P.output k d m) ε b,
        SameRadius w.problem.configuration a ∧ Separated w.problem.configuration b := by
  obtain ⟨B,δ,hB,hδ,hest⟩ := Layer.interior hn hk m hK hε
  obtain ⟨C,hc,hC⟩ := ebound hK
  have h : RemoteCommon k d (region n B) (P.output k d 0).value :=
    remote_of_packets hn hk hd (regcompact _ _) fun _ h =>
      ⟨P,fun x _ => by simpa using h.le⟩
  intro a ha b hb
  obtain ⟨_,_,hr⟩ := h a ha _ (half_pos hδ)
  let R := max B (C+b)
  have hBR : B ≤ R := le_max_left _ _
  have hclear (x : Point n) (hx : x ∈ K) : euclidean x + b ≤ R :=
    (add_le_add_left (hC x hx) b).trans (le_max_right _ _)
  obtain ⟨A,L,hg,hA,hL,_,herr⟩ := hr R (hB.trans_le hBR)
  have hs : region n B ⊆ A.zone := fun _ hx => A.controls hA (le_trans hx hBR)
  have hsep : b ≤ R := (le_add_of_nonneg_left hc.le).trans (le_max_right _ _)
  refine ⟨⟨Finish.problem A hk hd,⟨rfl,rfl⟩,
    Finish.solution L hk hd hL,Finish.clearance hb hclear hA,?_,?_⟩,hg.1.to_config,(hg.mono hsep).separated⟩
  · change ContDiffOn ℝ m (Finish.total L d) (exterior A.config)
    rw [A.exteriorConfig]
    exact Finish.total_smooth L hd m
  · refine hest A.zone A.zoneOpen hs (Finish.total L d) (P.output k d m).value
      (Finish.total_smooth L hd 2) (Finish.total_smooth L hd m) (Finish.total_pde L hd)
      (Finish.output_smooth P k hd m 2).contDiffOn
      (Finish.output_smooth P k hd m m).contDiffOn (Finish.output_pde P k hd m _) ?_
    intro x hx
    rw [Finish.exterior_eq L d (hs hx)]
    exact (herr x hx).trans_lt (half_lt_self hδ)

def Prescribed (k : ℝ) (d : Point n) (K : Set (Point n)) (v : JetField n m) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b →
    ∃ w : SynthesisWitness n m k d K v ε b, SameRadius w.problem.configuration a ∧ Separated w.problem.configuration b

lemma by_packets (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1) (hK : IsCompact K)
    (h : Closure.ByPackets k K v) : Prescribed k d K v := by
  intro e he
  obtain ⟨A,hA⟩ := h _ (half_pos he)
  let P := Runge.withIncident A ⟨d,hd⟩
  intro a ha b hb
  obtain ⟨w,hw⟩ := packet hn hk hd m hK P (half_pos he) a ha b hb
  have hp : P.output k d m = ⟨Runge.packet A k⟩ := by
    exact congrArg JetField.mk (Runge.withIncident_eq A k ⟨d,hd⟩ m)
  have herr := w.witness.approximation
  rw [← hp] at hA
  refine ⟨⟨w.problem,w.fixed_incident,w.witness.solution,w.witness.clearance,
    w.witness.regularity,?_⟩,hw⟩
  simpa only [add_halves] using cm_error_triangle herr hA

lemma Prescribed.all_clearances (h : Prescribed k d K v) (hb : 0 < b) :
    Closure.AtClearance k d K v b := by
  intro e he
  obtain ⟨w,_⟩ := h e he 1 zero_lt_one b hb
  exact ⟨w⟩

theorem packet_iff (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1) (hK : IsCompact K) :
    Prescribed k d K v ↔ Closure.ByPackets k K v := by
  refine ⟨fun h => ?_,by_packets hn hk hd hK⟩
  obtain ⟨B,hB,hs⟩ := Closure.threshold hn hK
  exact (hs _ le_rfl k hk d hd m v).mp (h.all_clearances hB)

theorem target (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1) (T : HelmholtzTarget n m k) :
    Prescribed k d T.carrier T.jets := by
  intro e he
  obtain ⟨A,hA⟩ := (Runge.herglotz hn m).approximation k hk d hd T _ (half_pos he)
  intro a ha b hb
  obtain ⟨w,hw⟩ := packet hn hk hd m T.carrier_compact A (half_pos he) a ha b hb
  refine ⟨⟨w.problem,w.fixed_incident,w.witness.solution,w.witness.clearance,
    w.witness.regularity,?_⟩,hw⟩
  simpa only [add_halves] using cm_error_triangle w.witness.approximation hA

/-- Every solution of the chosen physical problem has the required jets. -/
theorem Prescribed.every (hn : 2 ≤ n) (h : Prescribed k d K v) (hε : 0 < ε) :
    ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b →
      ∃ P : ExternalDirichletProblem n,
        P.k = k ∧ P.direction = d ∧ P.configuration.clearance K b ∧
        SameRadius P.configuration a ∧ Separated P.configuration b ∧
        Nonempty (ScatteringSolution P) ∧ RellichUnique P ∧
        ∀ V : ScatteringSolution P,
          ContDiffOn ℝ m V.total (exterior P.configuration) ∧ CmError K ⟨V.total⟩ v ε := by
  intro a ha b hb
  obtain ⟨W,hw⟩ := h ε hε a ha b hb
  let S := W.witness
  have hu := exterior_unique hn W.problem
  refine ⟨W.problem,W.fixed_incident.1,W.fixed_incident.2,S.clearance,hw.1,hw.2,⟨S.solution⟩,hu,?_⟩
  intro V
  refine ⟨(exterior_smooth hn V).1.of_le (WithTop.coe_le_coe.mpr le_top),hε,?_⟩
  intro α z hz
  have he := exterior_jets hn V S.solution α.val (clearance_in_exterior S.clearance hz)
  change ‖iteratedDirectionalDerivative α.val V.total z - _‖ < ε
  rw [he]
  exact S.approximation.2 α z hz

theorem equal_radius_synthesis (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (T : HelmholtzTarget n m k) (hε : 0 < ε) :
    ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b →
      ∃ P : ExternalDirichletProblem n,
        P.k = k ∧ P.direction = d ∧ P.configuration.clearance T.carrier b ∧
        (∀ p ∈ P.configuration.balls, p.radius = a) ∧ Separated P.configuration b ∧
        Nonempty (ScatteringSolution P) ∧ RellichUnique P ∧
        ∀ V : ScatteringSolution P,
          ContDiffOn ℝ m V.total (exterior P.configuration) ∧
          CmError T.carrier ⟨V.total⟩ T.jets ε :=
  (target hn hk hd T).every hn hε

/-- Both requested distances are chosen after fixing the common radius. -/
theorem Prescribed.independent (hn : 2 ≤ n) (h : Prescribed k d K v) (hε : 0 < ε) :
    ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → ∀ R : ℝ,
      ∃ P : ExternalDirichletProblem n,
        P.k = k ∧ P.direction = d ∧ P.configuration.clearance K b ∧
        SameRadius P.configuration a ∧ Separated P.configuration R ∧
        Nonempty (ScatteringSolution P) ∧ RellichUnique P ∧
        ∀ V : ScatteringSolution P,
          ContDiffOn ℝ m V.total (exterior P.configuration) ∧ CmError K ⟨V.total⟩ v ε := by
  intro a ha b hb R
  obtain ⟨P,hk,hd,hc,hr,hg,hv⟩ := h.every hn hε a ha (max b R) (hb.trans_le (le_max_left _ _))
  refine ⟨P,hk,hd,⟨hb,fun p hp x hx => (le_max_left _ _).trans_lt (hc.2 p hp x hx)⟩,
    hr,fun p hp q hq hne => ?_,hv⟩
  exact lt_of_le_of_lt (add_le_add_left (add_le_add_left (le_max_right _ _) _) _)
    (hg p hp q hq hne)
end Equal
end Passive
end
