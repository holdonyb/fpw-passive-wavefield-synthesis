import Passive.ProfileGrid

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}
namespace Beam
open Runge

/- Product majorant for the off-diagonal rows in the grid. -/
variable {M : ℕ}

def gap (i j : Fin M) : ℕ := (i.val - j.val) + (j.val - i.val)

theorem gap_lt (i j : Fin M) : gap i j < M := by
  unfold gap
  omega

theorem gap_pos {i j : Fin M} (h : i ≠ j) : 1 ≤ gap i j := by
  unfold gap
  omega

theorem gap_cast (i j : Fin M) :
    (gap i j : ℝ) = |(i.val : ℝ) - j.val| := by
  unfold gap
  rcases le_total i.val j.val with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

def kernel1 (p : ℕ) : ℝ := (Real.sqrt ((p:ℝ)+1))⁻¹

theorem kernel1_pos (p : ℕ) : 0 < kernel1 p := by unfold kernel1; positivity

theorem kernel1_telescope (p : ℕ) :
    kernel1 p ≤ 2 * (Real.sqrt ((p:ℝ)+1) - Real.sqrt p) := by
  have ht : 0 < Real.sqrt ((p:ℝ)+1) := by positivity
  have hle : 0 ≤ Real.sqrt ((p:ℝ)+1) - Real.sqrt p :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  rw [kernel1, inv_le_iff_one_le_mul₀ ht]
  nlinarith [Real.sq_sqrt (show 0 ≤ (p:ℝ)+1 by positivity), Real.sq_sqrt (Nat.cast_nonneg p),
    sq_nonneg (Real.sqrt ((p:ℝ)+1) - Real.sqrt p)]

theorem kernel1_sum (M : ℕ) :
    ∑ p ∈ Finset.range M, kernel1 p ≤ 2 * Real.sqrt M := by
  apply (Finset.sum_le_sum (s := Finset.range M)
    (fun p _ => kernel1_telescope p)).trans
  rw [← Finset.mul_sum]
  have hs := Finset.sum_range_sub (fun i => Real.sqrt (i : ℝ)) M
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Real.sqrt_zero, sub_zero] using
    (congrArg (2 * ·) hs).le

theorem gap_range (i : Fin M) (S : Finset (Fin M))
    (hi : Set.InjOn (gap i) ↑S) :
    ∑ j ∈ S, kernel1 (gap i j) ≤ 2 * Real.sqrt M := by
  rw [← Finset.sum_image hi]
  apply (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range M) ?_
    (fun j _ _ => (kernel1_pos j).le)).trans (kernel1_sum M)
  intro j hj
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_range.mpr (gap_lt _ _)

theorem gap_sum (i : Fin M) : ∑ j, kernel1 (gap i j) ≤ 4 * Real.sqrt M := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin M => j ≤ i)]
  apply (add_le_add (gap_range i _ ?_) (gap_range i _ ?_)).trans_eq (by ring)
  · intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    unfold gap at he
    omega
  · intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    unfold gap at he
    omega

def tileFactor (D : ℝ) (i j : Fin M) : ℝ :=
  Real.sqrt (D * M / ((gap i j:ℝ)+1))

theorem factor_sum {D : ℝ} (hD : 0 ≤ D) (i : Fin M) :
    ∑ j, tileFactor D i j ≤ (4 * Real.sqrt D) * M := by
  have he (j : Fin M) : tileFactor D i j = (Real.sqrt D * Real.sqrt M) * kernel1 (gap i j) := by
    rw [tileFactor, Real.sqrt_div (by positivity), Real.sqrt_mul hD, div_eq_mul_inv]
    rfl
  simp_rw [he]
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (gap_sum i) (by positivity : 0 ≤ Real.sqrt D * Real.sqrt M)).trans_eq
  calc
    _ = 4 * Real.sqrt D * (Real.sqrt (M:ℝ))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg M)]

theorem product_sum {D : ℝ} (hD : 0 ≤ D) (i : Grid n M) :
    (∑ j : Grid n M, ∏ l, tileFactor D (i l) (j l)) ≤
      (4 * Real.sqrt D)^n * (M:ℝ)^n := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin M)
    (fun l b => tileFactor D (i l) b)]
  apply (Finset.prod_le_prod (fun l _ => Finset.sum_nonneg (fun b _ => Real.sqrt_nonneg _))
    (fun l _ => factor_sum hD (i l))).trans_eq
  simp [mul_pow]

theorem product_majorant {r D : ℝ} (hn : 2 ≤ n) (hD : 1 ≤ D)
    (hr : 0 ≤ r) (i j : Grid n M)
    (he : ∀ l, r ≤ D * M / ((gap (i l) (j l):ℝ)+1)) :
    r ^ spread n ≤ ∏ l, tileFactor D (i l) (j l) := by
  have hz : 0 ≤ max 1 r := le_trans zero_le_one (le_max_left _ _)
  calc
    _ ≤ max 1 r ^ spread n := Real.rpow_le_rpow hr (le_max_right _ _) (spread_pos hn).le
    _ ≤ max 1 r ^ ((1/2:ℝ)*n) :=
      Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by unfold spread; linarith)
    _ = ∏ _ : Fin n, Real.sqrt (max 1 r) := by
      rw [Real.rpow_mul_natCast hz]
      simp [Real.sqrt_eq_rpow]
    _ ≤ _ := by
      refine Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _) (fun l _ => ?_)
      apply Real.sqrt_le_sqrt
      refine max_le ?_ (he l)
      rw [le_div_iff₀ (by positivity), one_mul]
      exact (show (gap (i l) (j l):ℝ) + 1 ≤ M by exact_mod_cast gap_lt _ _).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) hD)

theorem row_sum {D R : ℝ} {c : Grid n M → Point n}
    (hn : 2 ≤ n) (hD : 1 ≤ D) (hR : 0 ≤ R)
    (he : ∀ i j, i ≠ j → ∀ l,
      R / euclidean (c i - c j) ≤ D * M / ((gap (i l) (j l):ℝ)+1)) (i : Grid n M) :
    (∑ j : Grid n M, if i = j then (0:ℝ) else
      (R / euclidean (c i - c j)) ^ spread n) ≤
        (4 * Real.sqrt D)^n * (M:ℝ)^n := by
  apply (Finset.sum_le_sum _).trans (product_sum (zero_le_one.trans hD) i)
  intro j _
  split_ifs with h
  · exact Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)
  exact product_majorant hn hD (div_nonneg hR (enonneg _)) i j (he i j h)

def radius (M : ℕ) : ℝ := (M:ℝ)^2
def major (Q : Block n) : ℝ := 1 + 4/Q.h

theorem major_ge (Q : Block n) : 1 ≤ major Q :=
  le_add_of_nonneg_right (div_nonneg (by norm_num) Q.hp.le)

theorem radial_gap (Q : Block n) (hM : 0 < M) (i j : Grid n M) (l : Fin n) :
    |radius M * Q.tag i l - radius M * Q.tag j l| =
      (M:ℝ) * Q.h * gap (i l) (j l) := by
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [gap_cast, show radius M * Q.tag i l - radius M * Q.tag j l =
      ((M:ℝ)*Q.h) * (((i l).val:ℝ) - (j l).val) by
      unfold radius Block.tag Block.pitch
      field_simp
      ring, abs_mul, abs_of_pos (mul_pos (by exact_mod_cast hM) Q.hp)]

theorem gap_error {Q : Block n} {L : ℝ} {c : Grid n M → Point n} (hM : 0 < M)
    (hc : ∀ i, euclidean (c i - radius M • Q.tag i) ≤ L) (i j : Grid n M) (l : Fin n) :
    (M:ℝ) * Q.h * gap (i l) (j l) ≤ euclidean (c i - c j) + 2*L := by
  have h (i : Grid n M) : |c i l - radius M * Q.tag i l| ≤ L :=
    (coor _ l).trans (hc i)
  have h' : |c i l - c j l| ≤ euclidean (c i - c j) := coor (c i - c j) l
  rw [← radial_gap Q hM, abs_le]
  obtain ⟨hi,hi'⟩ := abs_le.mp (h i)
  obtain ⟨hj,hj'⟩ := abs_le.mp (h j)
  obtain ⟨ha,hb⟩ := abs_le.mp h'
  constructor <;> linarith

theorem pair_estimate {Q : Block n} {L B : ℝ} {c : Grid n M → Point n} (hM : 0 < M)
    (hB : 0 < B) (hlarge : 4*L + 2*B < (M:ℝ)*Q.h)
    (hc : ∀ i, euclidean (c i - radius M • Q.tag i) ≤ L) (i j : Grid n M) (hij : i ≠ j) :
    B < euclidean (c i - c j) ∧ ∀ l, radius M / euclidean (c i - c j) ≤
      major Q * M / ((gap (i l) (j l):ℝ)+1) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  obtain ⟨l₀,h₀⟩ := Function.ne_iff.mp hij
  have he : (M:ℝ) * Q.h ≤ euclidean (c i - c j) + 2*L := by
    exact (le_mul_of_one_le_right (mul_pos hm Q.hp).le
      (show 1 ≤ (gap (i l₀) (j l₀):ℝ) by exact_mod_cast gap_pos h₀)).trans
        (gap_error hM hc i j l₀)
  have hL : 0 ≤ L := (enonneg _).trans (hc i)
  have hdist : B < euclidean (c i - c j) := by linarith
  refine ⟨hdist,fun l => ?_⟩
  have hb : (M:ℝ)*Q.h * ((gap (i l) (j l):ℝ)+1) ≤ 4 * euclidean (c i - c j) := by
    linarith [gap_error hM hc i j l]
  have hd := hB.trans hdist
  have hp := Q.hp
  calc
    _ ≤ 4/Q.h * M / ((gap (i l) (j l):ℝ)+1) := by
      unfold radius
      rw [div_le_div_iff₀ hd (by positivity)]
      field_simp
      linarith
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hm.le

theorem radius_pos (hM : 0 < M) : 0 < radius M :=
  pow_pos (by exact_mod_cast hM) _

theorem radius_ratio (n : ℕ) (hM : 0 < M) :
    radius M ^ spread n / (M:ℝ)^n = (M:ℝ)⁻¹ := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hex : radius M ^ spread n = (M:ℝ) ^ ((n:ℝ) - 1) := by
    rw [radius, ← Real.rpow_natCast_mul hm.le]
    congr 1
    unfold spread
    push_cast
    ring
  rw [hex, Real.rpow_sub_one hm.ne', Real.rpow_natCast]
  field_simp

noncomputable def gridEquiv (n M : ℕ) : Fin (M^n) ≃ Grid n M :=
  (Fintype.equivFinOfCardEq (grid_card n M)).symm

def cloud (hM : 0 < M) (c : Grid n M → Point n) : Cloud n where
  N := M^n
  center := fun j => c (gridEquiv n M j)
  R := radius M
  N_pos := pow_pos hM _
  R_pos := radius_pos hM

def rowConstant (Q : Block n) := (4 * Real.sqrt (major Q))^n

theorem rowConstant_pos (Q : Block n) : 0 < rowConstant Q :=
  pow_pos (mul_pos (by norm_num) (Real.sqrt_pos_of_pos
    (lt_of_lt_of_le zero_lt_one (major_ge Q)))) _

theorem cloud_mean (hM : 0 < M) (c : Grid n M → Point n)
    (k : ℝ) (d x : Point n) :
    (cloud hM c).mean k d x =
      (∑ j, focus k d (radius M) (c j) x) / (M:ℂ)^n := by
  rw [Cloud.mean]
  simp only [cloud, Nat.cast_pow]
  exact congrArg (fun z : ℂ => z / (M:ℂ)^n)
    ((gridEquiv n M).sum_comp (fun j => focus k d (radius M) (c j) x))

theorem cloud_sparse {Q : Block n} {c : Grid n M → Point n} {B L δ : ℝ}
    (hn : 2 ≤ n) (hM : 0 < M) (hB : 0 < B) (hR : B < radius M)
    (hδ : (M:ℝ)⁻¹ < δ) (hlarge : 4*L + 2*B < (M:ℝ)*Q.h)
    (hc : ∀ i, euclidean (c i - radius M • Q.tag i) ≤ L)
    (hb : ∀ i, radius M / 2 ≤ euclidean (c i) ∧ euclidean (c i) ≤ 2*radius M) :
    (cloud hM c).sparse (rowConstant Q) B δ := by
  have hpair := pair_estimate hM hB hlarge hc
  rw [Cloud.sparse]
  simp only [cloud, Nat.cast_pow, radius_ratio n hM]
  refine ⟨hR,hδ,fun i => hb _,fun i j he => (hpair _ _
    ((gridEquiv n M).injective.ne he)).1,fun i => ?_⟩
  have h := row_sum hn (major_ge Q) (radius_pos hM).le
    (c:=c) (fun a b hab => (hpair a b hab).2) (gridEquiv n M i)
  rw [← (gridEquiv n M).sum_comp] at h
  simpa only [Equiv.apply_eq_iff_eq, rowConstant] using! h

end Beam
end Physical
end Passive
end
