import Passive.PointSamples

/-! Arbitrarily prescribed complex values and gradients at finitely many points. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Move
open Physical Physical.Layer
open Cavity
variable {n : ℕ} {k : ℝ}
variable {d : Point n} {x : Point n}

def mode (k : ℝ) (d x : Point n) (c : ℂ) (y : Point n) :=
  (c / planeWave k d x) * planeWave k d y

lemma mode_ok (k : ℝ) (hd : dot d d = 1) (x : Point n) (c : ℂ) :
    (∀ y, Regular k (mode k d x c) y) ∧ mode k d x c x = c ∧
    ∀ i : Fin n, directionalDerivative i (mode k d x c) x = I * k * d i * c := by
  have hp : planeWave k d x ≠ 0 := norm_ne_zero_iff.mp (by rw [planeNorm]; exact one_ne_zero)
  refine ⟨fun y => (Finish.plane_regular k hd y).mul _,div_mul_cancel₀ _ hp,?_⟩
  intro i
  have h := iter_mul (k := k) (x := x) (Filter.Eventually.of_forall (Finish.plane_regular k hd))
    (c / planeWave k d x) [i]
  change directionalDerivative i (mode k d x c) x = _ * directionalDerivative i (planeWave k d) x at h
  rw [h,directionalDerivative_planeWave,← mul_assoc,mul_comm (_ / _),mul_assoc,div_mul_cancel₀ _ hp]

theorem dipole (hk : 0 < k) (x : Point n) (j : Fin n) (c : ℂ) :
    ∃ v, (∀ y, Regular k v y) ∧ v x = 0 ∧
      ∀ i : Fin n, directionalDerivative i v x = if j = i then c else 0 := by
  let e : Point n := Pi.single j 1
  have he : dot e e = 1 := by simp [e,dot,Pi.single_apply]
  have hm : dot (-e) (-e) = 1 := by simpa [dot] using he
  let z := c / (2 * I * k)
  obtain ⟨hp,hv,hd⟩ := mode_ok k he x z
  obtain ⟨hq,hw,hb⟩ := mode_ok k hm x (-z)
  refine ⟨_,fun y => (hp y).add (hq y),by rw [hv,hw,add_neg_cancel],?_⟩
  intro i
  have h := dplus (dif (hp x).smooth) (dif (hq x).smooth) (Pi.single i 1)
  unfold directionalDerivative
  unfold D at h
  rw [h]
  change directionalDerivative i _ x + directionalDerivative i _ x = _
  rw [hd,hb,Pi.neg_apply,Complex.ofReal_neg]
  split_ifs with hi
  · subst i
    simp only [e, Pi.single_eq_same, Complex.ofReal_one, mul_one, z]
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp [Complex.I_ne_zero]
    ring
  · simp [e,Ne.symm hi]

theorem first_data (hk : 0 < k) (hd : dot d d = 1) (x : Point n) (c : ℂ)
    (g : Fin n → ℂ) :
    ∃ v, Germ k {x} v ∧ v x = c ∧ ∀ i, directionalDerivative i v x = g i := by
  suffices ∀ J : Finset (Fin n), ∃ v, (∀ y, Regular k v y) ∧ v x = c ∧
      ∀ i ∈ J, directionalDerivative i v x = g i by
    obtain ⟨v,hv,hc,hg⟩ := this Finset.univ
    exact ⟨_,⟨univ,isOpen_univ,subset_univ _,fun y _ => hv y⟩,hc,fun i => hg i (Finset.mem_univ _)⟩
  intro J
  induction J using Finset.induction_on with
  | empty =>
    obtain ⟨hv,hc,_⟩ := mode_ok k hd x c
    exact ⟨_,hv,hc,by simp⟩
  | @insert j J hj ih =>
    obtain ⟨v,hv,hc,hg⟩ := ih
    obtain ⟨w,hw,h0,he⟩ := dipole hk x j (g j - directionalDerivative j v x)
    refine ⟨_,fun y => (hv y).add (hw y),by rw [hc,h0,add_zero],?_⟩
    intro i hi
    have hh : directionalDerivative i (fun z => v z + w z) x =
        directionalDerivative i v x + directionalDerivative i w x :=
      dplus (dif (hv x).smooth) (dif (hw x).smooth) _
    rw [hh,he]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp
    · have hj' : j ≠ i := fun h => hj (h.symm ▸ hi)
      rw [if_neg hj',add_zero,hg i hi]

/-- Without any consistency requirement one can prescribe a complex value and
the full complex gradient at each member of any finite set. -/
theorem interpolate_first (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (S : Finset (Point n)) (f : Point n → ℂ) (g : Point n → Fin n → ℂ) (q : ℕ) :
    ExactAt k d S q (fun v x => v x = f x ∧ ∀ i, directionalDerivative i v x = g x i) := by
  choose u hu hf hg using fun x => first_data hk hd x (f x) (g x)
  have hA := interpolate_germs (S := S) hn hk hd (fun x _ => hu x) 1 q
  intro a ha b hb R
  obtain ⟨P,hk',hd',hc,hq,ha'',hr,hn',huniq,hv⟩ := hA a ha b hb R
  refine ⟨P,hk',hd',hc,hq,ha'',hr,hn',huniq,fun V => ⟨(hv V).1,?_⟩⟩
  intro x hx
  exact ⟨((hv V).2 x hx [] (Nat.zero_le _)).trans (hf x),
    fun i => ((hv V).2 x hx [i] le_rfl).trans (hg x i)⟩
end Move
end Passive
end
