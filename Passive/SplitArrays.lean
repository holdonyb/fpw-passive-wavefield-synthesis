import Passive.Movable

/-! Exact two-array response splitting with uniform exterior bounds. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Move
open Physical Physical.Layer
open Cavity
variable {n : ℕ} {k : ℝ}

variable {D E : Rig n} {s L N δ : ℝ}
  {P : Driver D k} {Q : Driver E k}

def LowTail (P : Driver D k) (s δ : ℝ) :=
  ∀ x, s < euclidean x → ∀ v w, ‖(P.lift v).f x - (P.lift w).f x‖ ≤ δ * ‖v-w‖

def Splittable (G : Gap D E s) (P : Driver D k) (Q : Driver E k) (L : ℝ) :=
  ∃ (a : G.union.Input → D.Input) (b : G.union.Input → E.Input),
    (∀ v, (G.merge (P.lift (a v)) (Q.lift (b v))).edge = v) ∧
    (∀ v w, ‖a v-a w‖ ≤ L * ‖v-w‖) ∧ (∀ v w, ‖b v-b w‖ ≤ L * ‖v-w‖)

lemma split_bound (G : Gap D E s)
    (hN : 0 ≤ N) (hq : Q.Cost s N) (ep : P.Exact) (eq : Q.Exact)
    (hδ : 0 ≤ δ) (ht : LowTail P s δ) (hs : δ*(1+N) ≤ 1/2) :
    Splittable G P Q (2*(1+N)) := by
  have he := G.combineDefect hN hq ep eq hδ ht
  obtain ⟨g,_,hg,hg',_⟩ := (G.combine P Q hN hq).inverse (by positivity) hs he
  have h (v w : G.union.Input) : ‖g v - g w‖ ≤ 2 * ‖v-w‖ :=
    (hg' v w).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  refine ⟨fun v => G.adjust Q (g v),fun v => G.right (g v),hg,fun v w => ?_,fun v w => ?_⟩
  · apply (G.adjustBound hN hq _ _).trans
    rw [mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h v w) (by positivity)
  exact (G.rightDiff _ _).trans ((h v w).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))

lemma Splittable.decompose (hn : 2 ≤ n) (hk : 0 < k) {G : Gap D E s}
    (h : Splittable G P Q L) (W : Beam G.union k) :
    ∃ (U : Beam D k) (V : Beam E k), (G.merge U V).edge = W.edge ∧
      ∀ x ∈ G.union.zone, U.f x + V.f x = W.f x := by
  obtain ⟨a,b,hg,_,_⟩ := h
  exact ⟨_,_,hg W.edge,fun x hx =>
    Boundary.trace_unique _ hn hk _ W (hg W.edge) hx⟩

lemma Splittable.tail (hn : 2 ≤ n) (hk : 0 < k) {G : Gap D E s}
    (h : Splittable G P Q L) (R : Driver G.union k) (hr : R.Exact)
    {B : ℝ} (hb : G.union.Enclosed B) (hδ : 0 ≤ δ)
    (hp : LowTail P B δ) (hq : LowTail Q B δ) : LowTail R B (2*δ*L) := by
  obtain ⟨a,b,hg,ha,hb'⟩ := h
  intro x hx v w
  have hz : x ∈ G.union.zone := fun i =>
    lt_of_lt_of_le (by linarith [hb i]) (elower _ _)
  have he (u) : (R.lift u).f x = (P.lift (a u)).f x + (Q.lift (b u)).f x :=
    Boundary.trace_unique _ hn hk (R.lift u) _ ((hr u).trans (hg u).symm) hz
  rw [he,he]
  apply (Gap.sumLip ((hp x hx _ _).trans (mul_le_mul_of_nonneg_left (ha _ _) hδ))
    ((hq x hx _ _).trans (mul_le_mul_of_nonneg_left (hb' _ _) hδ))).trans_eq
  ring

variable {X : Type} [TopologicalSpace X]
  {A T : X → Rig n} {F : ∀ t, Driver (A t) k} {H : ∀ t, Driver (T t) k}

structure Family (P : ∀ t, Driver (A t) k) : Prop where
  movable : Movable k A
  exact : ∀ t, (P t).Exact
  enclosed : ∃ B, ∀ t, (A t).Enclosed B
  tail : ∀ ε, 0 < ε → ∃ B, ∀ t, LowTail (P t) B ε

lemma union_box (G : ∀ t, Gap (A t) (T t) s)
    (f : Family F) (h : Family H) :
    ∃ B, ∀ t, (G t).union.Enclosed B := by
  obtain ⟨p,hp⟩ := f.enclosed
  obtain ⟨q,hq⟩ := h.enclosed
  refine ⟨max p q,fun t => ?_⟩
  rintro (i|j)
  · exact (hp t i).trans (le_max_left _ _)
  exact (hq t j).trans (le_max_right _ _)

lemma union_tail (hn : 2 ≤ n) (hk : 0 < k) (G : ∀ t, Gap (A t) (T t) s)
    (f : Family F) (h : Family H) (hL : 0 < L)
    (hc : ∀ t, Splittable (G t) (F t) (H t) L)
    (R : ∀ t, Driver (G t).union k) (hr : ∀ t, (R t).Exact)
    (ε : ℝ) (he : 0 < ε) : ∃ B, ∀ t, LowTail (R t) B ε := by
  let η := (ε/L)/2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨p,hp⟩ := f.tail η hη
  obtain ⟨q,hq⟩ := h.tail η hη
  obtain ⟨r,hr'⟩ := union_box G f h
  let B := max r (max p q)
  refine ⟨B,fun t => ?_⟩
  have hz : (G t).union.Enclosed B := fun j => (hr' t j).trans (le_max_left _ _)
  have hu := (hc t).tail hn hk (R t) (hr t) hz hη.le
    (fun x hx => hp t x (lt_of_le_of_lt ((le_max_left p q).trans (le_max_right _ _)) hx))
    (fun x hx => hq t x (lt_of_le_of_lt ((le_max_right p q).trans (le_max_right _ _)) hx))
  rwa [show 2*η*L = ε by unfold η; field_simp] at hu
end Move
end Passive
end
