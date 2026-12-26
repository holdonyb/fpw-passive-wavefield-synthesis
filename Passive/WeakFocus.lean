import Passive.WeakCloud

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

namespace WeakLayer

variable {B C M a t h η : ℝ} {U : Cloud n}

/-! # Normalization of the optical estimate and the profile phase -/

theorem focus_sum (hc : Scaled U a h t) (c : ℂ) (F G : Fin U.N → ℂ)
    (he : ∀ i, ‖((U.R^spread n : ℝ) : ℂ) * F i +
      (cap n a : ℂ) * c * G i‖ ≤ cap n a * η) :
    ‖(∑ i, F i) + (h:ℂ) * t * c * ((∑ i, G i)/(U.N:ℂ))‖ ≤ h * t * η := by
  have hp := power_pos U
  have hN := count_pos U
  have hN' : (U.N:ℂ) ≠ 0 := by exact_mod_cast U.N_pos.ne'
  have hc' : (cap n a : ℂ) = (h:ℂ) * t * ((U.R^spread n : ℝ) : ℂ) / U.N := by
    rw [show cap n a = _ from hc]
    push_cast
    rfl
  have heq : ((U.R^spread n : ℝ) : ℂ) *
      ((∑ i, F i) + (h:ℂ) * t * c * ((∑ i, G i)/(U.N:ℂ))) =
      ∑ i, (((U.R^spread n : ℝ) : ℂ) * F i + (cap n a : ℂ) * c * G i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc']
    field_simp
  apply le_of_mul_le_mul_left _ hp
  rw [← show ‖((U.R^spread n : ℝ) : ℂ)‖ = U.R^spread n from
      by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp],
    ← norm_mul, heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ : Fin U.N => cap n a * η) (fun i _ => he i)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show cap n a = _ from hc]
  field_simp

theorem phase (R : Radial n k) {β : ℂ} (hβ : β ≠ 0) :
    ∃ (t : ℝ) (z : ℂ), 0 < t ∧ ‖z‖ = 1 ∧ -(t:ℂ) * R.c * z = β := by
  let t := ‖β‖ / ‖R.c‖
  have hc := norm_pos_iff.mpr R.c_ne
  have hb := norm_pos_iff.mpr hβ
  have ht : 0 < t := div_pos hb hc
  have hp : -(t:ℂ) * R.c ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht.ne')) R.c_ne
  refine ⟨t,β/(-(t:ℂ)*R.c),ht,?_,mul_div_cancel₀ _ hp⟩
  rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  unfold t
  rw [div_mul_cancel₀ _ hc.ne', div_self hb.ne']

theorem focus_assemble {τ δ : ℝ} {β c z F G H : ℂ}
    (hh : 0 < h) (ht : 0 < t) (he : t * η ≤ τ/2) (hd : t*‖c‖ * δ ≤ τ/2)
    (hz : -(t:ℂ) * c * z = β)
    (h1 : ‖F + (h:ℂ) * t * c * G‖ ≤ h * t * η) (h2 : ‖G - z * H‖ ≤ δ) :
    ‖F - (h:ℂ) * (β * H)‖ ≤ τ*h := by
  have hb : ‖(h:ℂ) * t * c * (G-z*H)‖ ≤ h * (t*‖c‖*δ) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
  rw [show F - (h:ℂ) * (β*H) =
      (F + (h:ℂ)*t*c*G) - (h:ℂ)*t*c*(G-z*H) by rw [← hz]; ring]
  apply (norm_sub_le _ _).trans
  linarith [mul_le_mul_of_nonneg_left he hh.le, mul_le_mul_of_nonneg_left hd hh.le]

def FocusFit (R : Radial n k) (S : SphereData n) (d : Point n) (U : Cloud n)
    (ha : 0 < a) (B η : ℝ) : Prop :=
  ∀ i : Fin U.N, ∀ x : Point n, euclidean x ≤ B →
    ‖((U.R^spread n : ℝ) : ℂ) * avg S (drive k d (seat U ha i))
        (surface R (seat U ha i)) x +
      (cap n a : ℂ) * R.c * focus k d U.R (U.center i) x‖ ≤ cap n a * η

theorem cloud_realizes (hn : 2 ≤ n) (R : Radial n k) (S : SphereData n)
    (hh : 0 < h) (ht : 0 < t) (hU : Wide U B M C)
    (ha : 0 < a) (ha1 : a < 1) (hc : Scaled U a h t)
    (hf : n = 2 → R.f a ≠ 0) (ho : ∀ i, Control R S M (seat U ha i))
    {τ δ : ℝ} {d : Point n} {β z : ℂ} {H : Point n → ℂ}
    (he : t * η ≤ τ/2) (hd : t*‖R.c‖ * δ ≤ τ/2)
    (hz : -(t:ℂ)*R.c*z = β) (hfit : FocusFit R S d U ha B η)
    (hs : ∀ x, euclidean x ≤ B → ‖U.mean k d x - z * H x‖ ≤ δ) :
    (driver R S (rig hU ha ha1) hn (fun _ => hf) ho (fun _ => ha1)).Realizes
      d (fun x => (h:ℂ) * (β * H x)) B (τ*h) := by
  intro x hx
  apply focus_assemble hh ht he hd hz _ (hs x hx)
  exact focus_sum hc R.c
    (fun i => avg S (drive k d (seat U ha i)) (surface R (seat U ha i)) x)
    (fun i => focus k d U.R (U.center i) x) (fun i => hfit i x hx)

end WeakLayer
end Layer
end Physical
end Passive
end
