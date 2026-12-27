import Passive.ShellTest

/-! Open-set rigidity and sharp shell separation for a single prescribed experiment. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Sharp
open Cavity
open Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open Conservation Conservation.Outer Closure
variable {a b r t : ℝ} {u v : Point n → ℂ} {x y : Point n} {m : ℕ} {K U : Set (Point n)}

variable {P : ExternalDirichletProblem n}

lemma all_space_vanish (hn : 2 ≤ n) (hk : 0 < k) (hu : ContDiffOn ℝ 2 u univ)
    (he : HelmholtzEquation k u univ) (hs : Sommerfeld n k u) : ∀ x, u x = 0 := by
  let c : Configuration n := ⟨[], by simp⟩
  have hh : exterior c = univ := by ext; simp [exterior,c,Configuration.carrier]
  rw [← hh] at hu he
  have hv := exterior_vanish hn hk hu he hs (by simp [SoundSoft,c])
  exact fun x => hv (hh.symm ▸ mem_univ x : x ∈ exterior c)

/-- No total field from a nonempty array can coincide on any exterior
neighborhood with any entire classical Helmholtz solution. -/
theorem no_entire (hn : 2 ≤ n) (S : ScatteringSolution P) (hc : P.configuration.balls ≠ [])
    (hu : ContDiffOn ℝ 2 u univ) (he : HelmholtzEquation P.k u univ) (hx : x ∈ exterior P.configuration)
    (h : u =ᶠ[𝓝 x] S.total) : False := by
  have ho := exterior_open P.configuration
  have ht : EqOn u S.total (exterior P.configuration) := by
    have hs := hu.mono (subset_univ (exterior P.configuration))
    have hz := Continuation.propagate hn P.frequency_pos ho
      (Continuation.exterior_preconnected hn _) (hs.sub S.total_smooth)
      (helmholtz_sub ho hs S.total_smooth (fun y _ => he y (mem_univ _)) S.total_helmholtz)
      ⟨x, hx, mem_interior_iff_mem_nhds.mpr (h.mono fun _ hy => sub_eq_zero.mpr hy)⟩
    exact fun z hz' => sub_eq_zero.mp (hz hz')
  let f (z : Point n) := u z - planeWave P.k P.direction z
  have hf : EqOn f S.scattered (exterior P.configuration) := by
    intro y hy
    unfold f
    rw [ht hy,S.decomposition,add_sub_cancel_left]
  have hr : Sommerfeld n P.k f := by
    intro e he'
    obtain ⟨r,hr,hr'⟩ := S.outgoing e he'
    obtain ⟨b,hb⟩ := exterior_far P.configuration
    refine ⟨max r b,hr.trans_le (le_max_left _ _),fun y hy => ?_⟩
    have hw : f =ᶠ[𝓝 y] S.scattered :=
      (ho.eventually_mem (hb y ((le_max_right _ _).trans hy))).mono fun _ hz => hf hz
    rw [hw.fderiv_eq, hw.eq_of_nhds]
    exact hr' y ((le_max_left _ _).trans hy)
  have hp := (planeWave_contDiff P.k P.direction).contDiffOn (s := univ)
  have hw := all_space_vanish hn P.frequency_pos (hu.sub hp)
    (helmholtz_sub isOpen_univ hu hp he
      (helmholtzEquation_planeWave _ _ P.direction_unit)) hr
  exact nonempty_obstacle_scatters S hc fun y hy => (hf hy).symm.trans (hw y)

theorem no_packet_match (hn : 2 ≤ n) (S : ScatteringSolution P) (hc : P.configuration.balls ≠ [])
    (hx : x ∈ exterior P.configuration) (Q : WavePacket n) :
    ¬ Runge.packet Q P.k =ᶠ[𝓝 x] S.total :=
  no_entire hn S hc (Runge.packet_contDiff Q P.k 2).contDiffOn
    (Runge.packet_pde Q P.k univ) hx

/-- This single experiment witnesses a strict value gap on every surrounding
thick shell. The obstacle radii and angular arrangement are unrestricted. -/
theorem exact_shell_gap (hn : 2 ≤ n) (S : ScatteringSolution P) (hc : P.configuration.balls ≠ [])
    (ht : 0 < t) (htr : t < r)
    (hs : {x | t < euclidean x} ⊆ exterior P.configuration) (m : ℕ) :
    ¬ ByPackets P.k (shell n t r) (⟨S.total⟩ : JetField n m) := by
  intro h
  obtain ⟨f,hf,he⟩ := through_shell hn P.frequency_pos ht htr (S.total_smooth.mono hs)
    (fun z hz => S.total_helmholtz z (hs hz)) h
  let d : Sph n := ⟨P.direction,P.direction_unit⟩
  have hy : t < euclidean (r • d.val) := by
    rw [escale,ue,abs_of_pos (ht.trans htr),mul_one]
    exact htr
  exact no_entire hn S hc (fun z _ => (twice (hf z)).contDiffWithinAt)
    (fun z _ => (hf z).pde) (hs hy)
    ((isOpen_lt (continuous_const (y := t)) econt).eventually_mem hy |>.mono fun _ hz => he hz)

def unitObstacle (n : ℕ) : Configuration n :=
  ⟨[⟨0,1,one_pos⟩], by simp⟩

lemma beyond_unit (hb : 0 < b) (hs : K ⊆ {x | b+2 ≤ euclidean x}) :
    (unitObstacle n).clearance K b := by
  refine ⟨hb, ?_⟩
  intro p hp x hx
  obtain rfl := List.mem_singleton.mp hp
  change b < euclidean (x-0) - 1
  rw [sub_zero]
  have : b+2 ≤ euclidean x := hs hx
  linarith

theorem strict_value_gap (hn : 2 ≤ n) (S : ScatteringSolution P) (hc : P.configuration.balls ≠ [])
    (ht : 0 < t) (htr : t < r) (hs : {x | t < euclidean x} ⊆ exterior P.configuration) :
    ∃ e : ℝ, 0 < e ∧ ∀ A : WavePacket n, ∃ x ∈ shell n t r, e ≤ ‖Runge.packet A P.k x - S.total x‖ := by
  by_contra! he
  apply exact_shell_gap hn S hc ht htr hs 0
  intro e he'
  obtain ⟨A,hA⟩ := he e he'
  refine ⟨A,he',?_⟩
  rintro ⟨l,hl⟩ x hx
  obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
  exact hA x hx

/-- The shell depends only on the dimension and the clearance. For any k and d
the same unit ball realizes data separated in value from all free packets. -/
theorem one_ball_shell (hn : 2 ≤ n) (hk : 0 < k) {d : Point n} (hd : dot d d = 1) (hb : 0 < b) :
    ∃ S : ScatteringSolution (⟨k,d,unitObstacle n,hk,hd⟩ : ExternalDirichletProblem n),
      (unitObstacle n).clearance (shell n (b+2) (b+3)) b ∧
      (∀ m : ℕ, AtClearance k d (shell n (b+2) (b+3)) (⟨S.total⟩ : JetField n m) b) ∧
      ∃ e : ℝ, 0 < e ∧ ∀ A : WavePacket n,
        ∃ x ∈ shell n (b+2) (b+3), e ≤ ‖Runge.packet A k x - S.total x‖ := by
  let P : ExternalDirichletProblem n := ⟨k,d,unitObstacle n,hk,hd⟩
  obtain ⟨S⟩ := exterior_existence hn P
  have hc : (unitObstacle n).clearance (shell n (b+2) (b+3)) b :=
    beyond_unit hb (fun _ hx => hx.1)
  refine ⟨S,hc,?_,strict_value_gap (t := b+2) (r := b+3) hn S (by simp [P,unitObstacle])
    (by linarith) (by linarith) (clearance_in_exterior (beyond_unit hb (K := {x : Point n | b+2 < euclidean x})
      (fun x hx => (show b+2 < euclidean x from hx).le)))⟩
  intro m e he
  refine ⟨⟨P,⟨rfl,rfl⟩,S,hc,(exterior_smooth hn S).1.of_le
    (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)),he,?_⟩⟩
  intro a x _
  simpa using he
end Sharp
end Passive
end
