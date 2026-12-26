import Passive.Cavity

/-! Geometric criterion for the absence of any admissible inner ball, including the endpoint. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Cavity
open Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

variable {A : Rig n} {K : Set (Point n)} {b : ℝ} {d : Point n} {m : ℕ} {g : JetField n m}

/-- At this clearance every point of the filled set is within distance b
of the observation set. For compact sets this includes equality at a maximal hole. -/
def Blocked (K : Set (Point n)) (b : ℝ) :=
  ∀ x ∈ filled K, ∃ y ∈ K, euclidean (y-x) ≤ b

theorem no_inner (ha : Permitted K b A) (h : Blocked K b) : IsEmpty A.J := by
  constructor
  intro i
  have hx : (A.b i).center ∈ (A.b i).carrier := by
    change euclidean (_ - _) ≤ _
    rw [sub_self,ezero]
    exact (A.b i).radius_pos.le
  obtain ⟨y,hy,ht⟩ := h _ (ha.2 i hx)
  have hd := ha.1.2 _ (A.memConfig.mpr ⟨i,rfl⟩) y hy
  linarith [(A.b i).radius_pos]

theorem free_when_blocked (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hK : IsCompact K) (hb : 0 < b) (h : Blocked K b) :
    Closure.AtClearance k d K g b ↔ Closure.ByPackets k K g := by
  refine ⟨fun hf e he => ?_,fun hg => hg.reachable hn hk hd hK hb⟩
  obtain ⟨A,P,W,ha,_,hp⟩ := (fixed_clearance hn hk hd hK).2.mp hf e he
  letI := no_inner ha h
  have heq := trace_unique A hn hk W (lift A hn hk 0) (Subsingleton.elim _ _)
  have near : ∀ x, within P W x = Runge.packet P k x := by
    intro x
    have hx : x ∈ A.zone := fun i => isEmptyElim i
    simp [within,heq hx,response_zero A hn hk x hx]
  rw [show within P W = Runge.packet P k from funext near] at hp
  exact ⟨P,hp⟩

def singleBall (p : Ball n) : Rig n where
  J := Unit
  inst := inferInstance
  b := fun _ => p
  apart := fun i j h => False.elim (h (Subsingleton.elim i j))

lemma room_for_ball (hK : IsCompact K) (hb : 0 < b) (h : ¬Blocked K b) :
    ∃ p : Ball n, Permitted K b (singleBall p) := by
  unfold Blocked at h
  push Not at h
  obtain ⟨x,hx,h⟩ := h
  have hd : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ K, b < euclidean (y-x) - r := by
    rcases K.eq_empty_or_nonempty with rfl|hne
    · exact ⟨1,one_pos,fun _ h => h.elim⟩
    obtain ⟨y,hy,hm⟩ := hK.exists_isMinOn hne
      (econt.comp (continuous_id.sub (continuous_const (y := x)))).continuousOn
    have hh := h y hy
    refine ⟨(euclidean (y-x)-b)/2, by linarith, fun z hz => ?_⟩
    have h' : euclidean (y-x) ≤ euclidean (z-x) := hm.le hz
    linarith
  obtain ⟨r,hr,hd⟩ := hd
  let p : Ball n := ⟨x,r,hr⟩
  have hp : p.carrier ⊆ Kᶜ := by
    intro z hz hz'
    change euclidean (z-x) ≤ r at hz
    linarith [hd z hz']
  have hs : x ∈ p.carrier := by
    change euclidean (x-x) ≤ r
    rw [sub_self,ezero]
    exact hr.le
  refine ⟨p,⟨hb,?_⟩,fun _ => (inside_or_disjoint p hp).resolve_right
    (fun h' => Set.disjoint_left.mp h' hs hx)⟩
  intro a ha
  obtain ⟨i,rfl⟩ := (singleBall p).memConfig.mp ha
  exact hd

theorem blocked_iff (hK : IsCompact K) (hb : 0 < b) :
    Blocked K b ↔ ∀ A : Rig n, Permitted K b A → IsEmpty A.J := by
  refine ⟨fun h _ ha => no_inner ha h,fun h => ?_⟩
  by_contra hf
  obtain ⟨p,hp⟩ := room_for_ball hK hb hf
  exact (h _ hp).false ()
end Cavity
end Passive
end
