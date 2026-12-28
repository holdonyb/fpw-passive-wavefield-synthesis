import Passive.ScaledPole

/-! Test the whole sampled mean at once to accommodate arbitrary angular variation of the exact ball response. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Size
open Physical Physical.Layer
open Cavity Conservation Conservation.Outer Boundary Sharp Closure Equal
variable {n : ℕ} {k : ℝ}
variable {R : Radial n k} {b B η : ℝ} {u : Point n → ℂ}
  {F : StrongDual ℂ (Window n b)} {U : Cloud n} {d : Point n}

lemma pole_recip (R : Radial n k) (x y z : Point n) :
    pole R (x-y) z = pole R y (x-z) := by
  rw [pole,pole,show z-(x-y) = -((x-z)-y) by abel,eneg]

/-- Test all translated receivers in one bounded window. -/
lemma Sensor.approx (h : Sensor R u b F) (hn : 2 ≤ n) (d : Point n)
    (B : ℝ) (hη : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ y, D ≤ euclidean y → ∀ W : ℝ, 0 < W → W/2 ≤ euclidean y →
      ∀ x, euclidean x ≤ B →
      ‖((W^spread n : ℝ):ℂ) * (planeWave k d y * u (x-y)) -
        R.c * F (view b (focus_cont k d W y) x)‖ ≤ η := by
  obtain ⟨δ,hδ,he⟩ := eval_delta F hη
  obtain ⟨D,hD⟩ := focus_approx hn R d (B+(b+1)) hδ
  let M := |B| + (b+1) + 1
  have hp : 0 < b := h.pos
  refine ⟨max M D,lt_max_of_lt_left (by unfold M; positivity),?_⟩
  intro y hy W hW hw x hx
  have hl : b+1 < euclidean (x-y) := by
    have hM : M ≤ euclidean y := (le_max_left _ _).trans hy
    rw [ecomm]
    unfold M at hM
    linarith [elower y x,le_abs_self B]
  have hc : Continuous (fun z : region n (b+1) => pole R (x-y) z.val) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (pole_regular_on R ((show euclidean z.val ≤ b+1 from z.property).trans_lt hl)).smooth.continuousAt.comp
      continuous_subtype_val.continuousAt
  let G : Window n b := ⟨_,hc⟩
  rw [← h.point _ hl G (fun _ => rfl),← mul_assoc,← smul_eq_mul,← map_smul,
    ← smul_eq_mul R.c,← map_smul]
  apply le_of_lt (he _ _ ?_)
  intro z
  rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,view_eval,smul_eq_mul,smul_eq_mul]
  change ‖_ * pole R (x-y) z.val - _‖ ≤ δ
  rw [pole_recip]
  exact (hD y ((le_max_right _ _).trans hy) W hW hw _
    ((subtract_bound x z.val).trans (add_le_add hx z.property))).le

variable {h t τ δ : ℝ}

def Calibrated (U : Cloud n) (h t : ℝ) := h * t * (U.R ^ spread n) = U.N

lemma sensor_sum (hc : Calibrated U h t) (c : ℂ) (W G : Fin U.N → ℂ)
    (he : ∀ i, ‖((U.R^spread n : ℝ):ℂ) * W i - c * G i‖ ≤ η) :
    ‖(∑ i, W i) - (h:ℂ) * t * c * ((∑ i, G i)/(U.N:ℂ))‖ ≤ h * t * η := by
  have hp := WeakLayer.power_pos U
  have hN : (U.N:ℂ) ≠ 0 := by exact_mod_cast U.N_pos.ne'
  have hc' : (h:ℂ) * t * ((U.R^spread n : ℝ):ℂ) = U.N := by
    exact_mod_cast (show h*t*(U.R^spread n) = U.N from hc)
  have eq : ((U.R^spread n : ℝ):ℂ) *
      ((∑ i, W i) - (h:ℂ)*t*c*((∑ i, G i)/(U.N:ℂ))) =
      ∑ i, (((U.R^spread n : ℝ):ℂ) * W i - c * G i) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,mul_sub]
    congr 1
    field_simp
    linear_combination c * (∑ i, G i) * hc'
  apply le_of_mul_le_mul_left _ hp
  rw [← show ‖((U.R^spread n : ℝ):ℂ)‖ = U.R^spread n from
      by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp],
    ← norm_mul,eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ : Fin U.N => η) (fun i _ => he i)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← (show h*t*(U.R^spread n) = U.N from hc)]
  ring

lemma mean_view (U : Cloud n) (F : StrongDual ℂ (Window n b))
    (k : ℝ) (d x : Point n) :
    F (view b (cloud_continuous U k d) x) =
      (∑ i, F (view b (focus_cont k d U.R (U.center i)) x)) / U.N := by
  have he : view b (cloud_continuous U k d) x =
      ((U.N:ℂ)⁻¹) • ∑ i, view b (focus_cont k d U.R (U.center i)) x := by
    ext z
    simp only [ContinuousMap.smul_apply,ContinuousMap.sum_apply,view_eval,Cloud.mean,smul_eq_mul]
    rw [div_eq_mul_inv,mul_comm]
  rw [he,map_smul,map_sum,smul_eq_mul,mul_comm,div_eq_mul_inv]

lemma read_mean (F : StrongDual ℂ (Window n b))
    (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ ∀ (G H : Point n → ℂ) (cg : Continuous G) (ch : Continuous H)
      (z : ℂ) (x : Point n),
      (∀ y, euclidean y ≤ euclidean x+(b+1) → ‖G y - z * H y‖ < e) →
      ‖F (view b cg x) - z * F (view b ch x)‖ ≤ δ := by
  obtain ⟨e,he,h⟩ := eval_delta F hδ
  refine ⟨e,he,?_⟩
  intro G H cg ch z x hh
  rw [← smul_eq_mul z,← map_smul]
  apply le_of_lt (h _ _ ?_)
  intro v
  exact (hh (x-v.val) ((subtract_bound x v.val).trans (add_le_add le_rfl v.property))).le

open WeakLayer
variable {Q : Physical.Beam.Block n} {z β : ℂ} {M C : ℝ}

def cloudResponse (k : ℝ) (d : Point n) (u : Point n → ℂ) (U : Cloud n) (x : Point n) :=
  ∑ i, planeWave k d (U.center i) * u (x-U.center i)

theorem optical (hF : Sensor R u b F) (hn : 2 ≤ n) (hk : 0 < k)
    (hQ : Q.Safe d) (ht : 0 < t) (hτ : 0 < τ) (hz : (t:ℂ) * R.c * z = β) (B : ℝ) :
    ∃ D e : ℝ, 0 < D ∧ 0 < e ∧ ∀ {U : Cloud n} {h M C : ℝ}, 0 < h →
      D ≤ M → Wide U B M C → Calibrated U h t →
      (∀ x, euclidean x ≤ B+(b+1) → ‖U.mean k d x - z * Q.H k x‖ < e) →
      ∀ x, euclidean x ≤ B →
        ‖cloudResponse k d u U x - (h:ℂ) * (β * screenedProfile F hn hk hQ x)‖ ≤ τ*h := by
  let η := (τ/2) / t
  let δ := (τ/2) / (t * ‖R.c‖)
  have hc := norm_pos_iff.mpr R.c_ne
  have hη : 0 < η := div_pos (half_pos hτ) ht
  have hδ : 0 < δ := div_pos (half_pos hτ) (mul_pos ht hc)
  obtain ⟨e,he,he'⟩ := read_mean F hδ
  obtain ⟨D,hD,hD'⟩ := hF.approx hn d B hη
  refine ⟨D,e,hD,he,?_⟩
  intro U h M C hh hM hU hs hm x hx
  have hp := he' (U.mean k d) (Q.H k) (cloud_continuous _ _ _)
    (profile_continuous hn hk hQ) z x (fun y hy => hm y (hy.trans (add_le_add_left hx _)))
  apply focus_assemble (c := -R.c) hh ht
    ((le_div_iff₀' ht).mp (show η ≤ _ from le_rfl))
    (by rw [norm_neg];exact (le_div_iff₀' (mul_pos ht hc)).mp (show δ ≤ _ from le_rfl))
    (by rwa [neg_mul_neg]) _ hp
  rw [mean_view,mul_neg,neg_mul,← sub_eq_add_neg]
  apply sensor_sum hs
  intro i
  exact hD' _ (by linarith [hU.radius,hU.locations i,hU.region_pos]) _ U.R_pos (hU.locations i) x hx
end Size
end Passive
end
