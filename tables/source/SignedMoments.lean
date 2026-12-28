import Passive.PhysicalGap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Card

/-! A finite signed formula for a symmetric table of one homogeneous order. -/

noncomputable section
namespace Passive.Moment

variable {n m : ℕ}

abbrev Word (n m : ℕ) := Fin m → Fin n
abbrev Mask (m : ℕ) := Fin m → Bool

def sgn (b : Bool) : ℝ := if b then 1 else -1

def signProd (s : Mask m) : ℂ := ∏ t, (sgn (s t) : ℂ)

private def flipSlot (t : Fin m) (s : Mask m) : Mask m :=
  fun u => if u = t then !(s u) else s u

private theorem flipSlot_twice (t : Fin m) (s : Mask m) : flipSlot t (flipSlot t s) = s := by
  funext u
  by_cases h : u = t <;> simp [flipSlot, h]

private theorem signProd_flip (t : Fin m) (s : Mask m) :
    signProd (flipSlot t s) = -signProd s := by
  unfold signProd
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
      ← Finset.mul_prod_erase _ (fun u => (sgn (s u) : ℂ)) (Finset.mem_univ t)]
  have ht : (sgn (flipSlot t s t) : ℂ) = -(sgn (s t) : ℂ) := by
    cases h : s t <;> simp [flipSlot, h, sgn]
  rw [ht, neg_mul]
  congr 2
  apply Finset.prod_congr rfl
  intro u hu
  simp [flipSlot, (Finset.mem_erase.mp hu).1]

private def signedTerm (f : Fin m → Fin m) (s : Mask m) : ℂ :=
  signProd s * ∏ r, (sgn (s (f r)) : ℂ)

private theorem signSum_zero (f : Fin m → Fin m) (h : ¬Function.Surjective f) :
    (∑ s : Mask m, signedTerm f s) = 0 := by
  unfold Function.Surjective at h
  push Not at h
  obtain ⟨t, ht⟩ := h
  let e : Mask m ≃ Mask m := ⟨flipSlot t, flipSlot t, flipSlot_twice t, flipSlot_twice t⟩
  have hneg (s : Mask m) : signedTerm f (e s) = -signedTerm f s := by
    change signedTerm f (flipSlot t s) = _
    unfold signedTerm
    rw [signProd_flip, neg_mul]
    congr 2
    apply Finset.prod_congr rfl
    intro r _
    simp [flipSlot, ht r]
  have hs := e.sum_comp (signedTerm f)
  simp_rw [hneg] at hs
  rw [Finset.sum_neg_distrib] at hs
  exact (mul_eq_zero.mp (show (2 : ℂ) * (∑ s, signedTerm f s) = 0 by
    rw [two_mul, ← neg_eq_iff_add_eq_zero, hs])).resolve_left (by norm_num)

private theorem signSum_full (f : Fin m → Fin m) (h : Function.Surjective f) :
    (∑ s : Mask m, signedTerm f s) = (Fintype.card (Mask m) : ℂ) := by
  let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp h)
  have hterm (s : Mask m) : signedTerm f s = 1 := by
    have hp : (∏ r, (sgn (s (f r)) : ℂ)) = signProd s :=
      e.prod_comp (fun t => (sgn (s t) : ℂ))
    rw [signedTerm, hp, signProd, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro t _
    cases hst : s t <;> simp [sgn]
  simp [hterm]

/-- The signed sum of the coordinate vectors of the input word. -/
def rawVec (w : Word n m) (s : Mask m) : Point n :=
  fun i => ∑ t, if w t = i then sgn (s t) else 0

def tupleProd (v : Word n m) (x : Point n) : ℂ := ∏ r, (x (v r) : ℂ)

private theorem signed_expansion (v w : Word n m) (s : Mask m) :
    signProd s * tupleProd v (rawVec w s) =
      ∑ f : Fin m → Fin m, if w ∘ f = v then signedTerm f s else 0 := by
  have hcoord (r : Fin m) : (rawVec w s (v r) : ℂ) =
      ∑ t, if w t = v r then (sgn (s t) : ℂ) else 0 := by
    rw [rawVec, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : w t = v r <;> simp [h]
  unfold tupleProd
  simp_rw [hcoord]
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [Fintype.prod_ite_zero]
  have hi : (∀ r, w (f r) = v r) ↔ w ∘ f = v := funext_iff.symm
  by_cases h : w ∘ f = v
  · rw [if_pos (hi.mpr h), if_pos h]
    rfl
  · rw [if_neg (mt hi.mp h), if_neg h, mul_zero]

private def ontoSet (m : ℕ) : Finset (Fin m → Fin m) := by
  classical
  exact Finset.univ.filter Function.Surjective

private theorem mem_ontoSet (f : Fin m → Fin m) :
    f ∈ ontoSet m ↔ Function.Surjective f := by
  classical
  simp [ontoSet]

private theorem sumMasks (v w : Word n m) :
    (∑ s : Mask m, signProd s * tupleProd v (rawVec w s)) =
      ∑ f ∈ ontoSet m, if w ∘ f = v then (Fintype.card (Mask m) : ℂ) else 0 := by
  classical
  simp_rw [signed_expansion]
  rw [Finset.sum_comm, ontoSet, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hw : w ∘ f = v
  · by_cases hf : Function.Surjective f
    · simp [hw, hf, signSum_full f hf]
    · simp [hw, hf, signSum_zero f hf]
  · simp [hw]

private theorem sumWords (B : Word n m → ℂ)
    (hs : ∀ w (σ : Equiv.Perm (Fin m)), B (w ∘ σ) = B w)
    (v : Word n m) (f : Fin m → Fin m) (hf : Function.Surjective f) :
    (∑ w : Word n m, B w *
      (if w ∘ f = v then (Fintype.card (Mask m) : ℂ) else 0)) =
      B v * (Fintype.card (Mask m) : ℂ) := by
  let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf)
  have hiff (w : Word n m) : w ∘ f = v ↔ w = v ∘ e.symm := by
    change w ∘ e = v ↔ _
    constructor
    · intro h
      rw [← h]
      funext i
      simp
    · intro h
      rw [h]
      funext i
      simp
  simp_rw [hiff, mul_ite, mul_zero]
  simp [hs]

private def normalization (m : ℕ) : ℂ :=
  (Fintype.card (Mask m) : ℂ) * ((ontoSet m).card : ℂ)

private theorem normalization_ne_zero (m : ℕ) : normalization m ≠ 0 := by
  have hm : 0 < Fintype.card (Mask m) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => true⟩
  have ho : 0 < (ontoSet m).card :=
    Finset.card_pos.mpr ⟨id, (mem_ontoSet _).mpr Function.surjective_id⟩
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr ho.ne')

def rawWeight (B : Word n m → ℂ) (w : Word n m) (s : Mask m) : ℂ :=
  B w * signProd s / normalization m

/-- Signed polarization in ordered coordinates, including the empty tuple. -/
theorem raw_moment (B : Word n m → ℂ)
    (hs : ∀ w (σ : Equiv.Perm (Fin m)), B (w ∘ σ) = B w)
    (v : Word n m) :
    (∑ w : Word n m, ∑ s : Mask m, rawWeight B w s * tupleProd v (rawVec w s)) = B v := by
  simp_rw [rawWeight, div_mul_eq_mul_div, ← Finset.sum_div, mul_assoc,
    ← Finset.mul_sum, sumMasks]
  apply (div_eq_iff (normalization_ne_zero m)).mpr
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _f ∈ ontoSet m, B v * (Fintype.card (Mask m) : ℂ) := by
      apply Finset.sum_congr rfl
      intro f hf
      exact sumWords B hs v f ((mem_ontoSet f).mp hf)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, normalization]
      ring

end Passive.Moment
end
