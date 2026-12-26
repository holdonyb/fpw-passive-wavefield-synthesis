import Passive.PacketControl
import Passive.Filled

/-! The local and inner-packet criteria. Necessity and remote realization preserve the original fixed clearance. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Cavity
open Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

variable {A : Rig n} {K : Set (Point n)} {b ε : ℝ} {m : ℕ}

def Permitted (K : Set (Point n)) (b : ℝ) (A : Rig n) : Prop :=
  A.config.clearance K b ∧ ∀ i, (A.b i).carrier ⊆ filled K

lemma rim_on (a : Ball n) (u : Sph n) : rim a u.val ∈ a.boundary := by
  change euclidean (a.center + a.radius • u.val - a.center) = a.radius
  rw [add_sub_cancel_left,escale,abs_of_pos a.radius_pos,Beam.eunit u.property,mul_one]

lemma Permitted.fits (ha : Permitted K b A) : Fits A (filled K) := by
  intro i u
  exact ha.2 i (show euclidean (rim _ u.val - (A.b i).center) ≤ (A.b i).radius from
    le_of_eq (rim_on (A.b i) u))

/-- Classical local field, imposed only on the open part outside the balls.
Zero trace is a limit from the exterior. No boundary jets are prescribed. -/
structure Local (k : ℝ) (K : Set (Point n)) (A : Rig n) (v : Point n → ℂ) where
  U : Set (Point n)
  opened : IsOpen U
  surrounding : filled K ⊆ U
  two : ContDiffOn ℝ 2 v (U ∩ A.zone)
  pde : HelmholtzEquation k v (U ∩ A.zone)
  trace : ∀ i (u : Sph n), Tendsto v (𝓝[A.zone] (rim (A.b i) u.val)) (𝓝 0)

def ByLocal (k : ℝ) (K : Set (Point n)) (v : JetField n m) (b : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (A : Rig n) (w : Point n → ℂ),
    Permitted K b A ∧ Nonempty (Local k K A w) ∧ CmError K ⟨w⟩ v ε

def ByInner (k : ℝ) (K : Set (Point n)) (v : JetField n m) (b : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (A : Rig n) (P : WavePacket n) (W : Beam A k),
    Permitted K b A ∧ Cancels (Runge.packet P k) W ∧ CmError K ⟨within P W⟩ v ε

lemma select_inner (c : Configuration n) (hc : c.clearance K b) :
    ∃ (A : Rig n) (U : Set (Point n)), Permitted K b A ∧ IsOpen U ∧
      filled K ⊆ U ∧ U ∩ A.zone ⊆ exterior c ∧ ∀ i, A.b i ∈ c.balls := by
  classical
  let p := fun a : Ball n => a.carrier ⊆ filled K
  let t : Configuration n :=
    ⟨c.balls.filter (fun a => decide (p a)), c.pairwise_disjoint.filter _⟩
  let A := indexed t
  have hf (a : Ball n) : a ∈ t.balls ↔ a ∈ c.balls ∧ p a := by simp [t]
  have hh (i : A.J) := (hf (A.b i)).mp ((indexed_mem t).mpr ⟨i,rfl⟩)
  let s := {a : Ball n | a ∈ c.balls ∧ ¬p a}
  let U := ⋂ a ∈ s, (a.carrier)ᶜ
  have hs : s.Finite := c.balls.finite_toSet.subset fun _ ha => ha.1
  refine ⟨A,U,⟨⟨hc.1,?_⟩,fun i => (hh i).2⟩,hs.isOpen_biInter
    (fun a _ => (ball_compact a).isClosed.isOpen_compl),?_,?_,fun i => (hh i).1⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := A.memConfig.mp ha
    exact hc.2 _ (hh i).1
  · intro x hx
    refine mem_iInter₂.mpr fun a ha => ?_
    have hd : a.carrier ⊆ Kᶜ := fun y hy hy' =>
      clearance_in_exterior hc hy' (mem_iUnion₂.mpr ⟨a,ha.1,hy⟩)
    exact fun hy => Set.disjoint_left.mp ((inside_or_disjoint a hd).resolve_left ha.2) hy hx
  · rintro x ⟨hx,hy⟩ h
    obtain ⟨a,ha,hh'⟩ := mem_iUnion₂.mp h
    by_cases h' : p a
    · have hm : x ∈ exterior t := (indexed_zone t).symm ▸ hy
      exact hm (mem_iUnion₂.mpr ⟨a,(hf a).mpr ⟨ha,h'⟩,hh'⟩)
    exact mem_iInter₂.mp hx a ⟨ha,h'⟩ hh'

variable {d : Point n} {v : JetField n m}

theorem local_of_actual (h : Closure.AtClearance k d K v b) :
    ByLocal k K v b := by
  intro e he
  obtain ⟨w⟩ := h e he
  let c := w.problem.configuration
  let V := w.witness.solution
  obtain ⟨A,U,ha,ho,hf,hz,hm⟩ := select_inner c w.witness.clearance
  refine ⟨A,V.total,ha,⟨⟨U,ho,hf,V.total_smooth.mono hz,?_,?_⟩⟩,w.witness.approximation⟩
  · have h' : HelmholtzEquation w.problem.k V.total (U ∩ A.zone) :=
      fun x hx => V.total_helmholtz x (hz hx)
    rw [w.fixed_incident.1] at h'
    exact h'
  · intro i u
    obtain ⟨h0,hv⟩ := V.sound_soft _ (hm i) _ (rim_on _ u)
    rw [← h0,← nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds
      (ho.mem_nhds (hf (ha.fits i u))))]
    exact hv.mono hz

theorem actual_of_inner (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hK : IsCompact K) (h : ByInner k K v b) :
    Closure.AtClearance k d K v b := by
  intro e he
  obtain ⟨A,P,W,ha,hw,hv⟩ := h _ (half_pos he)
  obtain ⟨w,_⟩ := realize_packet hn hk hd m hK ha.1 P hw 0 (half_pos he)
  exact ⟨⟨w.problem,w.fixed_incident,w.witness.solution,w.witness.clearance,w.witness.regularity,
    by simpa only [add_halves] using cm_error_triangle w.witness.approximation hv⟩⟩

theorem local_of_inner (h : ByInner k K v b) : ByLocal k K v b := by
  intro e he
  obtain ⟨A,P,W,ha,hw,hv⟩ := h e he
  refine ⟨A,within P W,ha,⟨⟨univ,isOpen_univ,subset_univ _,
    (within_smooth P W (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).mono inter_subset_right,
    fun _ hx => (within_regular P W hx.2).pde,?_⟩⟩,hv⟩
  intro i u
  have hp := (Runge.packet_contDiff P k 0).continuous.continuousAt
    (x := rim (A.b i) u.val) |>.continuousWithinAt (s := A.zone)
  unfold within
  simpa only [hw i u,add_neg_cancel] using hp.tendsto.add (W.trace i u)
end Cavity
end Passive
end
