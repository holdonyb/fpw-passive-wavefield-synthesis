import Passive.WeakFocus

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

namespace WeakLayer

variable {B C M a t h η τ : ℝ} {U : Cloud n}

/-! # Simultaneous sample accuracy, separation and capacity inversion -/

theorem choose_sample (hn : 2 ≤ n) {d p : Point n} {K : Set (Point n)} {ε : ℝ}
    (P : Profile k d p K ε) (hB : 0 < B) (hM : 0 < M) (hh : 0 < h) (ht : 0 < t)
    {δ a₀ : ℝ} (hδ : 0 < δ) (ha₀ : 0 < a₀) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ (U : Cloud n) (a : ℝ), 0 < a ∧ a < a₀ ∧ Wide U B M P.C ∧ Scaled U a h t ∧
      ∀ x, euclidean x ≤ B → ‖U.mean k d x - z * P.H x‖ ≤ δ := by
  obtain ⟨q,hq,hinv⟩ := capSmall hn ha₀
  have hp := mul_pos hh ht
  obtain ⟨U,hU,hmean⟩ := P.sample z hz (4*(B+M+1)) (min δ (q/(h*t)))
    (by positivity) (lt_min hδ (div_pos hq hp))
  have he : h*t * U.R ^ spread n / U.N < q := by
    have hr := (lt_min_iff.mp hU.2.1).2
    have hu := (lt_div_iff₀ hp).mp hr
    rwa [mul_div_assoc, mul_comm (h*t)]
  obtain ⟨a,ha,ha',hc⟩ := hinv _ (div_pos (mul_pos hp (power_pos U)) (count_pos U)) he
  exact ⟨U,a,ha,ha',wide_of_sparse hB hM hU,hc,
    fun x hx => (lt_min_iff.mp (hmean x (by linarith))).1.le⟩

theorem apply_sample (hn : 2 ≤ n) (R : Radial n k) (S : SphereData n)
    {d p : Point n} (E : Estimates R S d) {K : Set (Point n)} {ε : ℝ}
    (P : Profile k d p K ε) {β z : ℂ} (ht : 0 < t) (hz : ‖z‖ = 1)
    (hphase : -(t:ℂ) * R.c * z = β) (hτ : 0 < τ) (hh : 0 < h)
    (hsmall : rate R t * h * P.C ≤ τ/2) (hB : 0 < B) :
    ∃ (A : Rig n) (L : Driver A k), A.Remote B ∧ L.Cost B (rate R t*h) ∧ L.Defect τ ∧
      L.Realizes d (fun x => (h:ℂ) * (β * P.H x)) B (τ*h) := by
  have hc_pos := norm_pos_iff.mpr R.c_ne
  let η := (τ/2) / t
  let δ := (τ/2) / (t * ‖R.c‖)
  have hη : 0 < η := div_pos (half_pos hτ) ht
  have hδ : 0 < δ := div_pos (half_pos hτ) (mul_pos ht hc_pos)
  obtain ⟨a₁,M₁,ha₁,hM₁,hopt⟩ := E.bound
  obtain ⟨a₂,M₂,ha₂,hM₂,hfocus⟩ := E.focus_bound hB hη
  obtain ⟨a₃,ha₃,hself⟩ := imprint_small hn R S (half_pos hτ)
  have hM : 0 < max M₁ M₂ := hM₁.trans_le (le_max_left _ _)
  obtain ⟨U,a,ha,ha',hU,hscale,hmean⟩ := choose_sample hn P hB hM hh ht hδ
    (lt_min zero_lt_one (lt_min ha₁ (lt_min ha₂ ha₃))) hz
  simp only [lt_min_iff] at ha'
  obtain ⟨ha1,hab,haf,has⟩ := ha'
  have ho (i : Fin U.N) : Control R S (max M₁ M₂) (seat U ha i) :=
    fun x hx => hopt _ hab x ((le_max_left _ _).trans hx)
  have he (i : Fin U.N) : Diagonal R S (τ/2) (seat U ha i) :=
    (hself _ has).2.2
  have hf : n = 2 → R.f a ≠ 0 :=
    (hself (seat U ha ⟨0,U.N_pos⟩) has).1
  have hfit : FocusFit R S d U ha B η := by
    intro i x hx
    have hloc := hU.locations i
    have hfar : M₂ ≤ euclidean (U.center i) := by
      linarith [hU.radius,le_max_right M₁ M₂]
    exact hfocus (seat U ha i) haf hfar U.R U.R_pos
      (show U.R ≤ 2 * euclidean (U.center i) by linarith) x hx
  refine ⟨rig hU ha ha1, driver R S _ hn (fun _ => hf) ho (fun _ => ha1), remote hU ha ha1,
    cloud_cost hn R S hh ht hU ha ha1 hscale hf ho,
    cloud_defect hn R S hh ht hU ha ha1 hscale hf ho hτ hsmall he, ?_⟩
  exact cloud_realizes hn R S hh ht hU ha ha1 hscale hf ho
    (mul_div_cancel₀ (τ/2) ht.ne').le
    (mul_div_cancel₀ (τ/2) (mul_pos ht hc_pos).ne').le hphase hfit hmean

end WeakLayer

theorem weak_raw (hn : 2 ≤ n) (_hk : 0 < k) (R : Radial n k) (S : SphereData n)
    {d a : Point n} (_hd : dot d d = 1) (E : Estimates R S d)
    {K : Set (Point n)} {ε : ℝ} (P : Profile k d a K ε) {β : ℂ} (hβ : β ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ τ : ℝ, 0 < τ → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ B : ℝ, 0 < B →
      ∃ (A : Rig n) (L : Driver A k), A.Remote B ∧ L.Cost B (M*h) ∧ L.Defect τ ∧
        L.Realizes d (fun x => (h:ℂ) * (β * P.H x)) B (τ*h) := by
  -- The positivity and direction conditions are already accounted for by the supplied estimates.
  obtain ⟨t,z,ht,hz,hphase⟩ := WeakLayer.phase R hβ
  have hM := WeakLayer.rate_pos R ht
  refine ⟨WeakLayer.rate R t, hM, ?_⟩
  intro τ hτ
  have hp := mul_pos hM P.C_pos
  refine ⟨(τ/2)/(WeakLayer.rate R t * P.C), div_pos (half_pos hτ) hp, ?_⟩
  intro h hh hsmall B hB
  have hs : WeakLayer.rate R t * h * P.C ≤ τ/2 := by
    rw [mul_comm (WeakLayer.rate R t), mul_assoc]
    exact ((lt_div_iff₀ hp).mp hsmall).le
  exact WeakLayer.apply_sample hn R S E P ht hz hphase hτ hh hs hB

end Layer
end Physical
end Passive
end
