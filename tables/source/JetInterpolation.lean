import JetConditions
import JetMoments

/-! Exact interpolation of a compatible ordered coordinate jet at one point. -/

noncomputable section
namespace Passive.Moment

open Runge
variable {n j : ℕ} {k : ℝ} {a : List (Fin n) → ℂ} {ι : Type}

private def scaled (k : ℝ) (a : List (Fin n) → ℂ) (l : List (Fin n)) : ℂ :=
  a l / (Complex.I * (k : ℂ))^l.length

private theorem scaled_trace (hk : 0 < k) (ha : Compatible k j a)
    (l : List (Fin n)) (hl : l.length + 2 ≤ j) :
    (∑ i : Fin n, scaled k a (i :: i :: l)) = scaled k a l := by
  have hsq : (Complex.I * (k : ℂ))^2 = -((k : ℂ)^2) := by
    rw [mul_pow, Complex.I_sq, neg_one_mul]
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  change (∑ i : Fin n, a (i :: i :: l) / (Complex.I * (k : ℂ))^(l.length + 2)) =
    a l / (Complex.I * (k : ℂ))^l.length
  rw [← Finset.sum_div, ha.2 l hl, pow_add, hsq]
  field_simp

private def orderTable (k : ℝ) (a : List (Fin n) → ℂ) (m : ℕ) : Word n m → ℂ :=
  fun v => scaled k a (List.ofFn v)

private theorem block_matches (hn : 2 ≤ n) (ha : Compatible k j a)
    (m : ℕ) (hm : m ≤ j) (l : List (Fin n)) (hl : l.length = m) :
    (block hn (orderTable k a m)).value l = scaled k a l := by
  have hsym (w : Word n m) (σ : Equiv.Perm (Fin m)) :
      orderTable k a m (w ∘ σ) = orderTable k a m w := by
    have hp := σ.ofFn_comp_perm w
    have he := ha.1 _ _ (by simpa using hm) hp
    simp only [orderTable, scaled, he, List.length_ofFn]
  subst m
  have h := block_same hn (orderTable k a l.length) hsym l.get
  simpa only [orderTable, List.ofFn_get] using h

private theorem descend [Fintype ι] (hk : 0 < k) (ha : Compatible k j a)
    (A : Atoms n ι)
    (htop : ∀ l : List (Fin n), l.length ≤ j → j ≤ l.length + 1 →
      A.value l = scaled k a l)
    (l : List (Fin n)) (hl : l.length ≤ j) : A.value l = scaled k a l := by
  suffices ∀ r : ℕ, ∀ w : List (Fin n), w.length + r = j →
      A.value w = scaled k a w from this (j - l.length) l (by omega)
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro w hw
    by_cases hr : r < 2
    · exact htop w (by omega) (by omega)
    rw [← A.trace w, ← scaled_trace hk ha w (by omega)]
    apply Finset.sum_congr rfl
    intro i _
    apply ih (r - 2) (by omega)
    simp only [List.length_cons]
    omega

private def Atoms.toPacket [Fintype ι] (A : Atoms n ι) (k : ℝ) (p : Point n) :
    WavePacket n :=
  let e := (Fintype.equivFin ι).symm
  { count := Fintype.card ι
    amplitude := fun t => A.mass (e t) / planeWave k (A.dir (e t)).val p
    direction := fun t => (A.dir (e t)).val
    unit := fun t => (A.dir (e t)).property }

private theorem factor_mon (k : ℝ) (d : Point n) (l : List (Fin n)) :
    factor k d l = (Complex.I * (k : ℂ))^l.length * mon d l := by
  induction l with
  | nil => simp [factor, mon]
  | cons i l ih =>
    rw [factor, ih, List.length_cons, pow_succ]
    simp only [mon, List.map_cons, List.prod_cons]
    ring

private theorem Atoms.packet_value [Fintype ι] (A : Atoms n ι)
    (k : ℝ) (p : Point n) (l : List (Fin n)) :
    iteratedDirectionalDerivative l (packet (A.toPacket k p) k) p =
      (Complex.I * (k : ℂ))^l.length * A.value l := by
  let e := (Fintype.equivFin ι).symm
  rw [packet_jet, Atoms.value, Finset.mul_sum, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro t _
  change A.mass (e t) / planeWave k (A.dir (e t)).val p *
    factor k (A.dir (e t)).val l * planeWave k (A.dir (e t)).val p = _
  have hp : planeWave k (A.dir (e t)).val p ≠ 0 := Complex.exp_ne_zero _
  rw [factor_mon]
  field_simp

private theorem from_top [Fintype ι] (hk : 0 < k) (p : Point n) (ha : Compatible k j a)
    (A : Atoms n ι)
    (htop : ∀ l : List (Fin n), l.length ≤ j → j ≤ l.length + 1 →
      A.value l = scaled k a l) :
    ∃ P : WavePacket n, ∀ l : List (Fin n), l.length ≤ j →
      iteratedDirectionalDerivative l (packet P k) p = a l := by
  refine ⟨A.toPacket k p, fun l hl => ?_⟩
  rw [A.packet_value, descend hk ha A htop l hl, scaled]
  have h : Complex.I * (k : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne')
  exact mul_div_cancel₀ (a l) (pow_ne_zero _ h)

/-- Every symmetric table satisfying the Helmholtz contractions is the exact jet
of a finite sum of real-direction plane waves at one prescribed point. -/
theorem packet_of_compatible {n : ℕ} {k : ℝ} {j : ℕ} {a : List (Fin n) → ℂ}
    (hn : 2 ≤ n) (hk : 0 < k) (p : Point n) (ha : Compatible k j a) :
    ∃ A : WavePacket n, ∀ l : List (Fin n), l.length ≤ j →
      iteratedDirectionalDerivative l (Runge.packet A k) p = a l := by
  cases j with
  | zero =>
    apply from_top hk p ha (block hn (orderTable k a 0))
    intro l hl _
    exact block_matches hn ha 0 le_rfl l (by omega)
  | succ m =>
    apply from_top hk p ha ((block hn (orderTable k a (m+1))).join
      (block hn (orderTable k a m)))
    intro l hl hu
    rw [Atoms.value_join]
    rcases (show l.length = m + 1 ∨ l.length = m by omega) with h | h
    · rw [block_matches hn ha (m+1) le_rfl l h,
          block_cross hn (orderTable k a m) l (Or.inl h), add_zero]
    · rw [block_cross hn (orderTable k a (m+1)) l (Or.inr (by omega)),
          block_matches hn ha m (by omega) l h, zero_add]

end Passive.Moment
end
