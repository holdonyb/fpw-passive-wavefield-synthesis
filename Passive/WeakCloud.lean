import Passive.WeakDefect

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

namespace WeakLayer

variable {B C M a t h : ℝ} {U : Cloud n}

def spacing (U : Cloud n) (i j : Fin U.N) : ℝ := euclidean (U.center i - U.center j)

def coefficient (U : Cloud n) (i j : Fin U.N) : ℝ :=
  if i = j then 0 else (U.R / spacing U i j) ^ spread n

/-- Distance conditions used separately on the target and on the other surfaces. -/
structure Wide (U : Cloud n) (B M C : ℝ) : Prop where
  region_pos : 0 < B
  threshold_pos : 0 < M
  radius : 4*(B+M+1) < U.R
  locations : ∀ i, U.R/2 ≤ euclidean (U.center i)
  apart : ∀ i j, i ≠ j → 4*(M+1) < spacing U i j
  rows : ∀ i, (∑ j, coefficient U i j) ≤ C * U.N

theorem wide_of_sparse (hB : 0 < B) (hM : 0 < M) {δ : ℝ}
    (hs : U.sparse C (4*(B+M+1)) δ) : Wide U B M C :=
  ⟨hB, hM, hs.1, fun i => (hs.2.2.1 i).1,
    fun i j hne => lt_trans (by linarith) (hs.2.2.2.1 i j hne), hs.2.2.2.2⟩

def seat (U : Cloud n) (ha : 0 < a) (i : Fin U.N) : Ball n :=
  ⟨U.center i,a,ha⟩

def rig (hU : Wide U B M C) (ha : 0 < a) (ha1 : a < 1) : Rig n where
  J := Fin U.N
  inst := inferInstance
  b := seat U ha
  apart := by
    intro i j hij
    change a + a < spacing U i j
    exact lt_trans (by linarith [hU.threshold_pos]) (hU.apart i j hij)

theorem remote (hU : Wide U B M C) (ha : 0 < a) (ha1 : a < 1) :
    (rig hU ha ha1).Remote B := by
  intro i
  change B + a < euclidean (U.center i)
  linarith [hU.region_pos, hU.threshold_pos, hU.radius, hU.locations i]

theorem inner_geo (hU : Wide U B M C) {x : Point n} (hx : euclidean x ≤ B)
    (i : Fin U.N) : M ≤ euclidean (x-U.center i) ∧ U.R ≤ 4*euclidean (x-U.center i) := by
  have h := elower (U.center i) x
  rw [ecomm] at h
  constructor <;> linarith [hU.region_pos,hU.threshold_pos,hU.radius,hU.locations i]

theorem edge_geo (hU : Wide U B M C) (ha : 0 < a) (ha1 : a < 1)
    (i j : Fin U.N) (hij : i ≠ j) (u : Sph n) :
    M ≤ euclidean (rim (seat U ha i) u.val - U.center j) ∧
      spacing U i j ≤ 4*euclidean (rim (seat U ha i) u.val - U.center j) := by
  have low := rimLower (seat U ha i) u (U.center j)
  change euclidean (U.center j - U.center i) - a ≤
    euclidean (U.center j - rim (seat U ha i) u.val) at low
  rw [ecomm (U.center j) (U.center i), ecomm (U.center j) (rim _ _)] at low
  change spacing U i j - a ≤ _ at low
  constructor <;> linarith [hU.apart i j hij,hU.threshold_pos]

theorem row_far (hU : Wide U B M C) (ha : 0 < a) (ha1 : a < 1) :
    RowFar (rig hU ha ha1) M :=
  fun i j hij u => (edge_geo hU ha ha1 i j hij u).1

def rate (R : Radial n k) (t : ℝ) : ℝ := (‖R.c‖+1) * t * (4:ℝ) ^ spread n

theorem rate_pos (R : Radial n k) (ht : 0 < t) : 0 < rate R t := by
  unfold rate
  positivity

theorem count_pos (U : Cloud n) : (0:ℝ) < U.N := by exact_mod_cast U.N_pos

theorem power_pos (U : Cloud n) : 0 < U.R ^ spread n :=
  Real.rpow_pos_of_pos U.R_pos _

def Scaled (U : Cloud n) (a h t : ℝ) : Prop :=
  cap n a = h * t * U.R ^ spread n / U.N

theorem major_scale (hn : 2 ≤ n) (R : Radial n k) (hh : 0 < h) (ht : 0 < t)
    (ha : 0 < a) (hc : Scaled U a h t) {x : Point n} {D : ℝ} (hD : 0 < D)
    (j : Fin U.N) (he : D ≤ 4 * euclidean (x-U.center j)) :
    major R (seat U ha j) x ≤ rate R t * h / U.N * (U.R/D)^spread n := by
  change (‖R.c‖+1) * cap n a / euclidean (x-U.center j) ^ spread n ≤ _
  rw [show cap n a = _ from hc]
  have hN := count_pos U
  have hW := U.R_pos
  have hp : 0 < D/4 := by positivity
  have hd : (D/4) ^ spread n ≤ euclidean (x-U.center j) ^ spread n :=
    Real.rpow_le_rpow hp.le (by linarith) (spreadPos hn).le
  apply (div_le_div_of_nonneg_left (by positivity)
    (Real.rpow_pos_of_pos hp _) hd).trans_eq
  rw [Real.div_rpow hD.le (by norm_num), Real.div_rpow hW.le hD.le, rate]
  field_simp

theorem major_sum (hn : 2 ≤ n) (R : Radial n k) (hh : 0 < h) (ht : 0 < t)
    (hU : Wide U B M C) (ha : 0 < a) (ha1 : a < 1) (hc : Scaled U a h t)
    {x : Point n} (hx : euclidean x ≤ B) :
    (∑ i, major R ((rig hU ha ha1).b i) x) ≤ rate R t * h := by
  change (∑ i, major R (seat U ha i) x) ≤ _
  calc
    _ ≤ ∑ _ : Fin U.N, rate R t * h / U.N := by
      apply Finset.sum_le_sum
      intro i _
      have ht' := major_scale hn R hh ht ha hc U.R_pos i (inner_geo hU hx i).2
      simpa only [div_self U.R_pos.ne', Real.one_rpow, mul_one] using ht'
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (count_pos U).ne'

theorem row_sum (hn : 2 ≤ n) (R : Radial n k) (hh : 0 < h) (ht : 0 < t)
    (hU : Wide U B M C) (ha : 0 < a) (ha1 : a < 1) (hc : Scaled U a h t)
    (i : (rig hU ha ha1).J) (u : Sph n) :
    (∑ j, row R (rig hU ha ha1) i u j) ≤ rate R t * h * C := by
  have hN := count_pos U
  have hR := rate_pos R ht
  calc
    _ ≤ ∑ j : Fin U.N, (rate R t * h / U.N) * coefficient U i j := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i = j
      · subst j
        simp [row,coefficient]
      · have hp : 0 < spacing U i j := lt_trans (by linarith [hU.threshold_pos])
          (hU.apart i j hij)
        have hij' : (show Fin U.N from i) ≠ (show Fin U.N from j) := hij
        simp only [row, if_neg hij, coefficient, if_neg hij']
        exact major_scale hn R hh ht ha hc hp j (edge_geo hU ha ha1 i j hij u).2
    _ ≤ (rate R t * h / U.N) * (C * U.N) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hU.rows i) (by positivity)
    _ = _ := by field_simp

theorem cloud_cost (hn : 2 ≤ n) (R : Radial n k) (S : SphereData n)
    (hh : 0 < h) (ht : 0 < t) (hU : Wide U B M C)
    (ha : 0 < a) (ha1 : a < 1) (hc : Scaled U a h t)
    (hf : n = 2 → R.f a ≠ 0) (ho : ∀ i, Control R S M (seat U ha i)) :
    (driver R S (rig hU ha ha1) hn (fun _ => hf) ho (fun _ => ha1)).Cost B
      (rate R t * h) := by
  intro x hx v w
  apply (field_bound R S (rig hU ha ha1) hn ho (fun _ => ha1) x
    (fun i => (inner_geo hU hx i).1) v w).trans
  exact mul_le_mul_of_nonneg_right (major_sum hn R hh ht hU ha ha1 hc hx) (norm_nonneg _)

theorem cloud_defect (hn : 2 ≤ n) (R : Radial n k) (S : SphereData n)
    (hh : 0 < h) (ht : 0 < t) (hU : Wide U B M C)
    (ha : 0 < a) (ha1 : a < 1) (hc : Scaled U a h t)
    (hf : n = 2 → R.f a ≠ 0) (ho : ∀ i, Control R S M (seat U ha i))
    {τ : ℝ} (hτ : 0 < τ) (hsmall : rate R t * h * C ≤ τ/2)
    (he : ∀ i, Diagonal R S (τ/2) (seat U ha i)) :
    (driver R S (rig hU ha ha1) hn (fun _ => hf) ho (fun _ => ha1)).Defect τ := by
  intro v w
  exact edge_defect R S (rig hU ha ha1) hn ho (fun _ => ha1) hτ he
    (row_far hU ha ha1) (fun i u => (row_sum hn R hh ht hU ha ha1 hc i u).trans hsmall) v w

end WeakLayer
end Layer
end Physical
end Passive
end
