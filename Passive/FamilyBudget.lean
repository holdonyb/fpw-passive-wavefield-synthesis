import Passive.MovingUnion
import Passive.SizeRemote

/-! Adding continuously parameterized profiles with prescribed radii, gaps and minimum counts. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Move
open Physical Physical.Layer
open Cavity
variable {n : ℕ} {k : ℝ}

open Equal Size
variable {ρ : ℝ}
variable {X : Type} [TopologicalSpace X] {d : Point n}
  {H J : X → Point n → ℂ} {c r : ℝ} {p q : ℕ}

structure FamilyBudget (ρ k : ℝ) (d : Point n) (H : X → Point n → ℂ) (c : ℝ) (p : ℕ) : Prop where
  budget : 0 ≤ c
  small : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t x, B ≤ euclidean x → ‖H t x‖ ≤ ε
  lift : ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 0 < B →
    ∃ (A : X → Rig n) (P : ∀ t, Driver (A t) k), Family P ∧
      ∀ t, Spaced (A t) ρ B ∧ (A t).Remote B ∧ p ≤ Fintype.card (A t).J ∧
        (P t).Cost B (Real.exp c - 1 + ε) ∧ (P t).Realizes d (H t) B ε

lemma FamilyBudget.add (hn : 2 ≤ n) (hk : 0 < k) (h : FamilyBudget ρ k d H c p)
    (g : FamilyBudget ρ k d J r q) :
    FamilyBudget ρ k d (fun t x => H t x + J t x) (c+r) (p+q) := by
  refine ⟨add_nonneg h.budget g.budget,?_,?_⟩
  · intro ε he
    obtain ⟨B,hB⟩ := h.small _ (half_pos he)
    obtain ⟨D,hD⟩ := g.small _ (half_pos he)
    refine ⟨max B D,fun t x hx => ?_⟩
    apply (norm_add_le _ _).trans
    exact (add_le_add (hB t x ((le_max_left _ _).trans hx))
      (hD t x ((le_max_right _ _).trans hx))).trans_eq (add_halves _)
  intro ε he
  obtain ⟨δ,hδ,hslack⟩ :=
    joinSlack (c := c) (f := 0) g.budget (le_rfl : (0:ℝ) ≤ 0) he
  simp only [zero_mul, zero_add] at hslack
  intro B hB
  have h₁ := h.lift _ hδ
  have h₂ := g.lift _ hδ
  obtain ⟨u,hu⟩ := g.small _ hδ
  obtain ⟨A,P,hP,hp⟩ := h₁ (max u B) (hB.trans_le (le_max_right _ _))
  obtain ⟨b,hb⟩ := hP.enclosed
  obtain ⟨y,hy⟩ := hP.tail _ hδ
  let s := max B (max (b+B) y)
  have hs : B ≤ s := le_max_left _ _
  have hsep : b+B ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hbs : b < s := by linarith
  have ht (t : X) : LowTail (P t) s δ :=
    fun _ hx => hy t _ (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hx)
  obtain ⟨T,Q,hQ,hq⟩ := h₂ s (hB.trans_le hs)
  let G : ∀ t, Gap (A t) (T t) s := fun t =>
    ⟨fun i => (hb t i).trans hbs.le,(hq t).2.1⟩
  let M := Real.exp c - 1 + δ
  let N := Real.exp r - 1 + δ
  have hM : 0 ≤ M := add_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr h.budget)) hδ.le
  have hN : 0 ≤ N := add_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr g.budget)) hδ.le
  have hcost (t : X) : (P t).Cost B M :=
    fun _ hx => (hp t).2.2.2.1 _ (hx.trans (le_max_right _ _))
  have hcost' (t : X) : (Q t).Cost s N := (hq t).2.2.2.1
  have hreal (t : X) : (P t).Realizes d (H t) B δ :=
    fun _ hx => (hp t).2.2.2.2 _ (hx.trans (le_max_right _ _))
  have hj (t : X) (i : (A t).J) (v : Sph n) :
      ‖J t (rim ((A t).b i) v.val)‖ ≤ δ := by
    apply hu
    have hr := etris ((A t).b i).center (rim ((A t).b i) v.val) 0
    rw [sub_zero,sub_zero,ecomm,onrim] at hr
    linarith [(hp t).2.1 i,le_max_left u B]
  choose R hr hc hv using fun t => (G t).joined hN (hcost' t) hM (hcost t)
    (hP.exact t) (hQ.exact t) hs hδ.le hδ.le (hreal t) (hq t).2.2.2.2
    (hj t) (ht t) hslack.1
  refine ⟨_,R,Family.join hn hk G hbs hb hP hQ hN hcost' hδ.le ht hslack.1 R hr,
    fun t => ⟨spaced_union (G t) (hb t) hsep
      ((hp t).1.mono (le_max_right _ _)) ((hq t).1.mono hs),
      (G t).remote (fun i => lt_of_le_of_lt (add_le_add_left (le_max_right u B) _) ((hp t).2.1 i)) hs,
      ?_,(hc t).mono hslack.2.1,(hv t).mono hslack.2.2⟩⟩
  change p+q ≤ Fintype.card ((A t).J ⊕ (T t).J)
  rw [Fintype.card_sum]
  exact Nat.add_le_add (hp t).2.2.1 (hq t).2.2.1
end Move
end Passive
end
