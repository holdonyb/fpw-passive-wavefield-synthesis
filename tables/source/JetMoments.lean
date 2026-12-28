import SignedMoments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange

/-! Unit-direction atom families and the two adjacent homogeneous moments. -/

noncomputable section
namespace Passive.Moment

open Runge
variable {n m : ℕ} {ι κ : Type}

/-- Coordinate monomial indexed by an ordered list. -/
def mon (d : Point n) (l : List (Fin n)) : ℂ := (l.map fun i => (d i : ℂ)).prod

theorem mon_smul (d : Point n) (l : List (Fin n)) (r : ℝ) :
    mon (r • d) l = (r : ℂ)^l.length * mon d l := by
  induction l with
  | nil => simp [mon]
  | cons i l ih =>
    change (((r • d) i : ℝ) : ℂ) * mon (r • d) l =
      (r : ℂ)^(l.length + 1) * ((d i : ℂ) * mon d l)
    rw [ih, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, pow_succ]
    ring

theorem mon_ofFn (d : Point n) (v : Word n m) :
    mon d (List.ofFn v) = tupleProd v d := by
  rw [mon, List.map_ofFn, Fin.prod_ofFn]
  rfl

/-- The weights are already evaluated at the interpolation point. -/
structure Atoms (n : ℕ) (ι : Type) where
  dir : ι → Direction n
  mass : ι → ℂ

def Atoms.value [Fintype ι] (A : Atoms n ι) (l : List (Fin n)) : ℂ :=
  ∑ t, A.mass t * mon (A.dir t).val l

def Atoms.join (A : Atoms n ι) (B : Atoms n κ) : Atoms n (ι ⊕ κ) :=
  ⟨Sum.elim A.dir B.dir, Sum.elim A.mass B.mass⟩

theorem Atoms.value_join [Fintype ι] [Fintype κ] (A : Atoms n ι) (B : Atoms n κ)
    (l : List (Fin n)) : (A.join B).value l = A.value l + B.value l := by
  rw [Atoms.value, Fintype.sum_sum_type]
  rfl

theorem Atoms.trace [Fintype ι] (A : Atoms n ι) (l : List (Fin n)) :
    (∑ i : Fin n, A.value (i :: i :: l)) = A.value l := by
  unfold Atoms.value
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have hd : (∑ i, ((A.dir t).val i : ℂ) * ((A.dir t).val i : ℂ)) = 1 := by
    exact_mod_cast (A.dir t).property
  calc
    _ = ∑ i, (((A.dir t).val i : ℂ) * ((A.dir t).val i : ℂ)) *
        (A.mass t * mon (A.dir t).val l) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [mon, List.map_cons, List.prod_cons]
      ring
    _ = _ := by rw [← Finset.sum_mul, hd, one_mul]

private def unitOf (hn : 2 ≤ n) (x : Point n) : Direction n :=
  if h : x = 0 then
    ⟨unitAxis ⟨0, by omega⟩, dot_unitAxis_self _⟩
  else
    ⟨(euclidean x)⁻¹ • x, by
      have hpos := Physical.Beam.epos h
      rw [dot_scale, ← euclidean_sq]
      field_simp⟩

private theorem unitOf_recover (hn : 2 ≤ n) (x : Point n) :
    euclidean x • (unitOf hn x).val = x := by
  by_cases h : x = 0
  · subst x
    simp [euclidean, dot]
  · simp only [unitOf, dif_neg h]
    exact smul_inv_smul₀ (Physical.Beam.epos h).ne' x

private def negDir (d : Direction n) : Direction n :=
  ⟨-d.val, by simpa [dot] using d.property⟩

private theorem mon_neg (d : Point n) (l : List (Fin n)) :
    mon (-d) l = (-1 : ℂ)^l.length * mon d l := by
  simpa using mon_smul d l (-1)

abbrev BlockIndex (n m : ℕ) := (Word n m × Mask m) × Bool

private def weight (B : Word n m → ℂ) (w : Word n m) (s : Mask m) : ℂ :=
  rawWeight B w s * (euclidean (rawVec w s) : ℂ)^m

/-- Split a mass between antipodal directions to isolate one parity. -/
def block (hn : 2 ≤ n) (B : Word n m → ℂ) : Atoms n (BlockIndex n m) where
  dir t :=
    let d := unitOf hn (rawVec t.1.1 t.1.2)
    if t.2 then d else negDir d
  mass t :=
    let q := weight B t.1.1 t.1.2
    if t.2 then q / 2 else (-1 : ℂ)^m * q / 2

private theorem block_value (hn : 2 ≤ n) (B : Word n m → ℂ) (l : List (Fin n)) :
    (block hn B).value l =
      ∑ w : Word n m, ∑ s : Mask m,
        weight B w s * mon (unitOf hn (rawVec w s)).val l *
          ((1 + (-1 : ℂ)^m * (-1 : ℂ)^l.length) / 2) := by
  rw [Atoms.value, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_bool]
  simp only [block, Bool.false_eq_true, ↓reduceIte, negDir, mon_neg]
  ring

private theorem neg_sq (r : ℕ) : (-1 : ℂ)^r * (-1 : ℂ)^r = 1 := by
  rw [← mul_pow]
  simp

theorem block_same (hn : 2 ≤ n) (B : Word n m → ℂ)
    (hs : ∀ w (σ : Equiv.Perm (Fin m)), B (w ∘ σ) = B w)
    (v : Word n m) :
    (block hn B).value (List.ofFn v) = B v := by
  rw [block_value, List.length_ofFn, neg_sq]
  have h : ((1 + 1 : ℂ) / 2) = 1 := by norm_num
  rw [h, ← raw_moment B hs v]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro s _
  have hr := mon_smul (unitOf hn (rawVec w s)).val (List.ofFn v)
    (euclidean (rawVec w s))
  rw [unitOf_recover, List.length_ofFn, mon_ofFn] at hr
  rw [weight, mul_one, mul_assoc, ← hr]

theorem block_cross (hn : 2 ≤ n) (B : Word n m → ℂ) (l : List (Fin n))
    (hl : l.length = m + 1 ∨ m = l.length + 1) :
    (block hn B).value l = 0 := by
  have hp : (-1 : ℂ)^m * (-1 : ℂ)^l.length = -1 := by
    rcases hl with hl | hl
    · rw [hl, pow_succ, ← mul_assoc, neg_sq, one_mul]
    · rw [hl, pow_succ, mul_right_comm, neg_sq, one_mul]
  rw [block_value, hp]
  simp

end Passive.Moment
end
