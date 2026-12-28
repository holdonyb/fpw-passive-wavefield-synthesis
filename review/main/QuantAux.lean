import Passive.FirstSamples
import Passive.TranslatedShell

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
open Passive Passive.Physical Passive.Physical.Layer Passive.Cavity Passive.Move

namespace A1Quant

variable {n : ℕ} {k a b R ε : ℝ} {d : Point n}
  {K U : Set (Point n)} {S : Finset (Point n)} {u : Point n → ℂ}

/- No prescribed radius, frequency or incident direction is excluded. Nonzero
   somewhere on each patch has a different quantifier from nowhere vanishing. -/
theorem arbitrary_patch (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1) (ha : 0 < a) :
    let A := singleBall (Size.refBall n ha)
    ∃ (b : ℝ) (F : StrongDual ℂ (Size.Window n b)),
      Size.Sensor (RadialKernel.build hn hk) (lift A hn hk (A.input k d)).f b F ∧
      ∀ (v : Point n), dot v v = 1 → ∀ U : Set (Point n), IsOpen U → v ∈ U →
        ∃ w, dot w w = 1 ∧ F (Size.plane k b (-w)) ≠ 0 ∧ w ∈ U := by
  let A := singleBall (Size.refBall n ha)
  have ha' : A.config.balls ≠ [] := by simp [A,Rig.config,singleBall]
  obtain ⟨b,F,hF⟩ := Size.sensor_exists (RadialKernel.build hn hk) hn hk hd (A := A) ha'
  refine ⟨b,F,hF,?_⟩
  intro v hv U ho hu
  exact Size.near_nonzero hn F hF.active hv (p := fun x => x ∈ U) (ho.eventually_mem hu)

/- N is independent of the final remoteness, with no analogous uniformity in a. -/
theorem remote_packet (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1) (hK : IsCompact K)
    (P : WavePacket n) (ha : 0 < a) (he : 0 < ε) :
    ∃ N : ℝ, 0 < N ∧ ∀ s : ℝ, 0 < s →
      ∃ (T : Rig n) (Q : Driver T k), Equal.Spaced T a s ∧ T.Remote s ∧ Q.Exact ∧
        Q.Cost s N ∧ ∀ x ∈ K,
          ‖planeWave k d x + (Q.lift (T.input k d)).f x - Runge.packet P k x‖ ≤ ε := by
  have h : Size.RemoteCommon k d K (Runge.packet P k) := by
    refine Size.remote_of_packets hn hk hd hK (fun e he' => ?_)
    refine ⟨Runge.withIncident P ⟨d,hd⟩,fun x _ => ?_⟩
    rw [Runge.withIncident_eq P k ⟨d,hd⟩]
    simpa using he'.le
  exact h a ha ε he

/- A single continuous vector of observed samples suffices. No continuity of
   the entire exterior solution or its arbitrary interior extension is needed. -/
theorem family_observations {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {F : X → Point n → ℂ} {f : Y → X}
    (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1) (hK : IsCompact K)
    (hS : (S : Set (Point n)) ⊆ K) (hF : Variation k d K F) (hf : Continuous f)
    (m p : ℕ) (he : 0 < ε) (ha : 0 < a) (hb : 0 < b) (R : ℝ) :
    ∃ Z : Y → Observations S m, Continuous Z ∧ ∀ y,
      ∃ P : ExternalDirichletProblem n, Geometry k d K p a b R P ∧
        Nonempty (ScatteringSolution P) ∧ RellichUnique P ∧
        ∀ V : ScatteringSolution P,
          CmError K (⟨V.total⟩ : JetField n m) ⟨F (f y)⟩ (ε/2) ∧ sample S m V.total = Z y := by
  obtain ⟨G,hg,h⟩ := physical_family hn hk hd hK hS hF hf m p (half_pos he) a ha b hb R
  refine ⟨fun t => sample S m (G t),hg,?_⟩
  intro y
  obtain ⟨⟨P,W,hp,hw⟩,herr⟩ := h y
  have hc := hp.2.2.1
  refine ⟨P,hp,⟨W⟩,exterior_unique hn P,?_⟩
  intro V
  change CmError K (⟨V.total⟩ : JetField n m) ⟨F (f y)⟩ (ε/2) ∧
    sample S m V.total = sample S m (G y)
  rw [← hw] at herr ⊢
  refine ⟨⟨half_pos he,?_⟩,?_⟩
  · intro l x hx
    change ‖iteratedDirectionalDerivative l.val V.total x -
      iteratedDirectionalDerivative l.val (F (f y)) x‖ < ε/2
    rw [exterior_jets hn V W l.val (clearance_in_exterior hc hx)]
    exact herr.2 l x hx
  · funext t
    exact exterior_jets hn V W (List.ofFn t.2.2) (clearance_in_exterior hc (hS t.1.property))

/- Shrink the shell on its inner side. This permits one strict gap before
   the choice of a solution representative, even at obstacle contact. -/
theorem shell_uniform {P : ExternalDirichletProblem n} {t r : ℝ}
    (hn : 2 ≤ n) (hne : P.configuration.balls ≠ []) (c : Point n)
    (ht : 0 < t) (htr : t < r)
    (hs : ∀ x ∈ P.configuration.carrier, euclidean (x-c) ≤ t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (V : ScatteringSolution P) (m : ℕ) (v : JetField n m),
      Closure.ByPackets P.k (around c t r) v →
      ∃ x ∈ around c t r ∩ exterior P.configuration, δ < ‖v.value x - V.total x‖ := by
  obtain ⟨W⟩ := exterior_existence hn P
  let s := (t+r)/2
  have hts : t < s := by unfold s; linarith
  have hsr : s < r := by unfold s; linarith
  obtain ⟨δ,hδ,h⟩ := any_center_limits hn W hne c (ht.trans hts) hsr
    (fun z hz => (hs z hz).trans hts.le)
  have hsub : around c s r ⊆ around c t r := fun _ hx => ⟨hts.le.trans hx.1,hx.2⟩
  refine ⟨δ,hδ,?_⟩
  intro V m v hv
  have hi : Closure.ByPackets P.k (around c s r) v := by
    intro e he
    obtain ⟨A,hA⟩ := hv e he
    exact ⟨A,he,fun l x hx => hA.2 l x (hsub hx)⟩
  obtain ⟨x,hx,hx'⟩ := h m v hi
  have hz : x ∈ exterior P.configuration :=
    fun hm => (hts.trans_le hx.1).not_ge (hs x hm)
  refine ⟨x,⟨hsub hx,hz⟩,?_⟩
  rw [scattering_solution_total_eq_of_rellichUnique (exterior_unique hn P) V W hz]
  exact hx'

#print axioms arbitrary_patch
#print axioms remote_packet
#print axioms family_observations
#print axioms shell_uniform

end A1Quant
end
