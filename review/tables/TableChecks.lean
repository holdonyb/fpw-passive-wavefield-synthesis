import ExactTables

/- Independent interface checks for the six-file A1 supplement. -/

noncomputable section
open Set
open scoped Topology BigOperators ContDiff
open Passive Passive.Move Passive.Moment

namespace A1Tables

variable {n : ℕ} {k : ℝ} {d : Point n}
  {S : Finset (Point n)} {A : Point n → List (Fin n) → ℂ}
  {J : Point n → ℕ}

/-- Expand both sides, including one physical experiment for all points and all solutions. -/
theorem raw (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (S : Finset (Point n)) (J : Point n → ℕ)
    (A : Point n → List (Fin n) → ℂ) (q : ℕ) :
    (∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → ∀ R : ℝ,
      ∃ P : ExternalDirichletProblem n,
        P.k = k ∧ P.direction = d ∧ P.configuration.clearance (S : Set (Point n)) b ∧
        q ≤ P.configuration.balls.length ∧ (∀ p ∈ P.configuration.balls, p.radius = a) ∧
        (∀ p ∈ P.configuration.balls, ∀ s ∈ P.configuration.balls, p ≠ s →
          R + p.radius + s.radius < euclidean (p.center - s.center)) ∧
        Nonempty (ScatteringSolution P) ∧ RellichUnique P ∧
        ∀ V : ScatteringSolution P, ContDiffOn ℝ ∞ V.total (exterior P.configuration) ∧
          ∀ x ∈ S, ∀ l : List (Fin n), l.length ≤ J x →
            iteratedDirectionalDerivative l V.total x = A x l) ↔
      ∀ x ∈ S, (∀ l l' : List (Fin n), l.length ≤ J x → l.Perm l' → A x l = A x l') ∧
        ∀ l : List (Fin n), l.length + 2 ≤ J x →
          (∑ i : Fin n, A x (i :: i :: l)) = -((k : ℂ)^2) * A x l :=
  exact_tables_iff hn hk hd S J A q

theorem none (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (J : Point n → ℕ) (A : Point n → List (Fin n) → ℂ) (q : ℕ) :
    ExactAt k d ∅ q (fun v x => ∀ l : List (Fin n), l.length ≤ J x →
      iteratedDirectionalDerivative l v x = A x l) := by
  apply (exact_tables_iff hn hk hd ∅ J A q).mpr
  intro x hx
  simp at hx

theorem values (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (S : Finset (Point n)) (A : Point n → List (Fin n) → ℂ) (q : ℕ) :
    ExactAt k d S q (fun v x => ∀ l : List (Fin n), l.length ≤ 0 →
      iteratedDirectionalDerivative l v x = A x l) := by
  apply (exact_tables_iff hn hk hd S (fun _ => 0) A q).mpr
  intro x _
  constructor
  · intro l l' hl hp
    have hl' : l'.length ≤ 0 := hp.length_eq.symm.trans_le hl
    have h0 : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    have h1 : l' = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl')
    rw [h0,h1]
  intro l hl
  omega

/-- Enforcing only the highest available contraction would miss this case. -/
theorem lower_trace (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (x : Point n) (q : ℕ) :
    ¬ ExactAt k d {x} q (fun v y => ∀ l : List (Fin n), l.length ≤ 4 →
      iteratedDirectionalDerivative l v y = if l = [] then 1 else 0) := by
  intro ht
  have h := (exact_tables_iff hn hk hd {x} (fun _ => 4)
    (fun _ l => if l = [] then 1 else 0) q).mp ht
  have c := (h x (Finset.mem_singleton_self x)).2 [] (show 0 + 2 ≤ 4 by decide)
  have hsum : (∑ _i : Fin n, (0 : ℂ)) = -((k : ℂ)^2) * 1 := c
  rw [Finset.sum_const_zero, mul_one] at hsum
  exact (neg_ne_zero.mpr (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk.ne'))) hsum.symm

end A1Tables
end

#print axioms A1Tables.raw
#print axioms A1Tables.none
#print axioms A1Tables.values
#print axioms A1Tables.lower_trace
