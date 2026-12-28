import Passive.PhysicalGap

/-! Algebraic compatibility of all coordinate derivatives at one point. -/

namespace Passive.Moment

/-- Symmetry and Helmholtz traces through order `j`. -/
def Compatible {n : ℕ} (k : ℝ) (j : ℕ) (a : List (Fin n) → ℂ) : Prop :=
  (∀ l l' : List (Fin n), l.length ≤ j → l.Perm l' → a l = a l') ∧
  ∀ l : List (Fin n), l.length + 2 ≤ j →
    (∑ i : Fin n, a (i :: i :: l)) = -((k : ℂ)^2) * a l

end Passive.Moment
