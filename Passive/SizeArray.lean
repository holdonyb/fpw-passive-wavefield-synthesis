import Passive.IndependentBalls

/-! Costs and cross traces on a dilute array of balls at a prescribed positive radius. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Size
open Physical Physical.Layer
open Cavity Conservation Conservation.Outer Boundary Sharp Closure Equal
variable {n : ℕ} {k : ℝ}

open WeakLayer
variable {B C M a t h K : ℝ} {U : Cloud n}

def assembly (hU : Wide U B M C) (ha : 0 < a) (ham : a < M) : Rig n where
  J := Fin U.N
  inst := inferInstance
  b := seat U ha
  apart := by
    intro i j hij
    change a + a < spacing U i j
    exact lt_trans (by linarith [hU.threshold_pos]) (hU.apart i j hij)

theorem assembly_remote (hU : Wide U B M C) (ha : 0 < a) (ham : a < M) :
    (assembly hU ha ham).Remote B := by
  intro i
  change B + a < euclidean (U.center i)
  linarith [hU.region_pos, hU.threshold_pos, hU.radius, hU.locations i]

theorem surface_geo (hU : Wide U B M C) (ha : 0 < a) (ham : a < M)
    (i j : Fin U.N) (hij : i ≠ j) (u : Sph n) :
    M ≤ euclidean (rim (seat U ha i) u.val - U.center j) ∧
      spacing U i j ≤ 4*euclidean (rim (seat U ha i) u.val - U.center j) := by
  have low := rimLower (seat U ha i) u (U.center j)
  change euclidean (U.center j - U.center i) - a ≤
    euclidean (U.center j - rim (seat U ha i) u.val) at low
  rw [ecomm (U.center j) (U.center i), ecomm (U.center j) (rim _ _)] at low
  change spacing U i j - a ≤ _ at low
  constructor <;> linarith [hU.apart i j hij,hU.threshold_pos]

lemma assembly_spaced (hU : Wide U B M C) (ha : 0 < a) (ham : a < M) (hb : B ≤ M) :
    Spaced (assembly hU ha ham) a B := by
  refine ⟨fun _ => rfl,fun i j hij => ?_⟩
  change B + a + a < spacing U i j
  linarith [hU.apart i j hij,hU.threshold_pos]

def costRate (n : ℕ) (C t : ℝ) : ℝ := C * t * (4:ℝ) ^ spread n

theorem costRate_pos (n : ℕ) (hC : 0 < C) (ht : 0 < t) : 0 < costRate n C t := by
  unfold costRate
  positivity

theorem scale_bound (hn : 2 ≤ n) (hC : 0 < C) (hh : 0 < h) (ht : 0 < t)
    (hc : Calibrated U h t) {x : Point n} {D : ℝ} (hD : 0 < D)
    (j : Fin U.N) (he : D ≤ 4 * euclidean (x-U.center j)) :
    bound C x (U.center j) ≤ costRate n C t * h / U.N * (U.R/D)^spread n := by
  have hW := U.R_pos
  have hp : 0 < D/4 := by positivity
  have hd : (D/4) ^ spread n ≤ euclidean (x-U.center j) ^ spread n :=
    Real.rpow_le_rpow hp.le (by linarith) (spreadPos hn).le
  unfold bound
  apply (div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos hp _) hd).trans_eq
  rw [Real.div_rpow hD.le (by norm_num), Real.div_rpow hW.le hD.le, costRate,
    ← show h*t*(U.R^spread n) = U.N from hc]
  field_simp

theorem bound_sum (hn : 2 ≤ n) (hC : 0 < C) (hh : 0 < h) (ht : 0 < t)
    (hU : Wide U B M K) (ha : 0 < a) (ham : a < M) (hc : Calibrated U h t)
    {x : Point n} (hx : euclidean x ≤ B) :
    (∑ i, bound C x ((assembly hU ha ham).b i).center) ≤ costRate n C t * h := by
  change (∑ i, bound C x (U.center i)) ≤ _
  calc
    _ ≤ ∑ _ : Fin U.N, costRate n C t * h / U.N := by
      apply Finset.sum_le_sum
      intro i _
      have ht' := scale_bound hn hC hh ht hc U.R_pos i (inner_geo hU hx i).2
      simpa only [div_self U.R_pos.ne', Real.one_rpow, mul_one] using ht'
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (count_pos U).ne'

theorem cross_sum (hn : 2 ≤ n) (hC : 0 < C) (hh : 0 < h) (ht : 0 < t)
    (hU : Wide U B M K) (ha : 0 < a) (ham : a < M) (hc : Calibrated U h t)
    (i : (assembly hU ha ham).J) (u : Sph n) :
    (∑ j, cross (assembly hU ha ham) C i u j) ≤ costRate n C t * h * K := by
  have hN := count_pos U
  have hR := costRate_pos n hC ht
  calc
    _ ≤ ∑ j : Fin U.N, (costRate n C t * h / U.N) * coefficient U i j := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i = j
      · subst j
        simp [cross,coefficient]
      · have hp : 0 < spacing U i j := lt_trans (by linarith [hU.threshold_pos])
          (hU.apart i j hij)
        have hij' : (show Fin U.N from i) ≠ (show Fin U.N from j) := hij
        simp only [cross, if_neg hij, coefficient, if_neg hij']
        exact scale_bound hn hC hh ht hc hp j (surface_geo hU ha ham i j hij u).2
    _ ≤ (costRate n C t * h / U.N) * (K * U.N) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hU.rows i) (by positivity)
    _ = _ := by field_simp

variable {hn : 2 ≤ n} {hk : 0 < k} {τ : ℝ}

lemma array_cost (hU : Wide U B M K) (ha : 0 < a) (ham : a < M)
    (ho : Control hn hk a M C) (hC : 0 < C) (hh : 0 < h) (ht : 0 < t)
    (hc : Calibrated U h t) :
    (independent ho hC (A := assembly hU ha ham) (fun _ => rfl)).Cost B
      (costRate n C t*h) := by
  intro x hx v w
  apply (field_bound ho hC (A := assembly hU ha ham) (fun _ => rfl)
    x (fun i => (inner_geo hU hx i).1) v w).trans
  exact mul_le_mul_of_nonneg_right (bound_sum hn hC hh ht hU ha ham hc hx) (norm_nonneg _)

lemma array_defect (hU : Wide U B M K) (ha : 0 < a) (ham : a < M)
    (ho : Control hn hk a M C) (hC : 0 < C) (hh : 0 < h) (ht : 0 < t)
    (hc : Calibrated U h t) (hτ : 0 < τ) (hs : costRate n C t*h*K ≤ τ) :
    (independent ho hC (A := assembly hU ha ham) (fun _ => rfl)).Defect τ :=
  independent_defect ho hC _ hτ (fun i j hij u => (surface_geo hU ha ham i j hij u).1)
    (fun i u => (cross_sum hn hC hh ht hU ha ham hc i u).trans hs)

lemma array_field (hn : 2 ≤ n) (hk : 0 < k) (hU : Wide U B M K) (ha : 0 < a)
    (ham : a < M) {x : Point n} (hx : euclidean x ≤ B) (d : Point n) :
    field hn hk (assembly hU ha ham) ((assembly hU ha ham).input k d) x =
      cloudResponse k d (solo hn hk (refBall n ha) (drive k d (refBall n ha))).f U x := by
  apply Finset.sum_congr rfl
  intro j _
  exact signal_shift hn hk ha (p := seat U ha j) rfl
    (ham.trans_le (inner_geo hU hx j).1) d
end Size
end Passive
end
