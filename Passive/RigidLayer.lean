import Passive.SizeArray

/-! Weak realization with an exact single-ball response and no small-radius hypothesis. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Size
open Physical Physical.Layer
open Cavity Conservation Conservation.Outer Boundary Sharp Closure Equal
variable {n : ℕ} {k : ℝ}

open Physical.Beam WeakLayer
variable {a b h t τ : ℝ} {d : Point n} {Q : Block n} {R : Radial n k}
  {F : StrongDual ℂ (Window n b)}

def Weak (a : ℝ) (k : ℝ) (d : Point n) (H : Point n → ℂ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ τ : ℝ, 0 < τ → ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ h : ℝ, 0 < h → h < h₀ → ∀ B : ℝ, 0 < B →
    ∃ (A : Rig n) (L : Driver A k), Spaced A a B ∧ A.Remote B ∧ L.Cost B (M*h) ∧ L.Defect τ ∧
      L.Realizes d (fun x => (h:ℂ) * H x) B (τ*h)

lemma calibrate {U : Cloud n} (hh : 0 < h) (ht : 0 < t)
    (he : U.R ^ spread n / U.N = (h*t)⁻¹) : Calibrated U h t := by
  have hp := mul_pos hh ht
  have hn := count_pos U
  rw [div_eq_iff hn.ne'] at he
  unfold Calibrated
  rw [he,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

theorem rigid_layer (hn : 2 ≤ n) (hk : 0 < k) (ha : 0 < a)
    (hF : Sensor R (solo hn hk (refBall n ha) (drive k d (refBall n ha))).f b F)
    (hQ : Q.Safe d) {β : ℂ} (hβ : β ≠ 0) :
    Weak a k d (fun x => β * screenedProfile F hn hk hQ x) := by
  obtain ⟨t,z,ht,hz,hphase⟩ := WeakLayer.phase R hβ
  have hz' : (t:ℂ)*R.c*(-z) = β := by rw [← hphase,neg_mul,neg_mul,mul_neg]
  obtain ⟨M,C,ham,hC,ho⟩ := control_exists hn hk ha
  have hp := costRate_pos n hC ht
  refine ⟨_,hp,?_⟩
  intro τ hτ
  have hpos := mul_pos hp (rowConstant_pos Q)
  refine ⟨τ/(costRate n C t * rowConstant Q),div_pos hτ hpos,?_⟩
  intro h hh hsmall B hB
  have hs : costRate n C t * h * rowConstant Q ≤ τ := by
    rw [mul_comm (costRate n C t),mul_assoc]
    exact ((lt_div_iff₀ hpos).mp hsmall).le
  obtain ⟨D,e,hD,he,hopt⟩ := optical hF hn hk hQ ht hτ hz' B
  let W := max (max B (b+1)) (max M D)
  have hBW : B ≤ W := (le_max_left _ _).trans (le_max_left _ _)
  have hbW : b+1 ≤ W := (le_max_right _ _).trans (le_max_left _ _)
  have hMW : M ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have hDW : D ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  have hW := hB.trans_le hBW
  obtain ⟨U,hU,hscale,hmean⟩ :=
    prescribed_sample hn hk hQ (ρ := (h*t)⁻¹) (by positivity) (-z) (by simpa using hz)
      (4*(B+W+1)) e (by positivity) he
  have hw := wide_of_sparse hB hW hU
  have hcal := calibrate hh ht hscale
  have hctrl : Size.Control hn hk a W C :=
    fun p heq x hx => ho p heq x (hMW.trans hx)
  have haw := ham.trans_le hMW
  refine ⟨assembly hw ha haw, independent hctrl hC (fun _ => rfl),
    assembly_spaced hw ha haw hBW,assembly_remote hw ha haw,
    array_cost hw ha haw hctrl hC hh ht hcal,
    array_defect hw ha haw hctrl hC hh ht hcal hτ hs,?_⟩
  intro x hx
  change ‖field hn hk (assembly hw ha haw) ((assembly hw ha haw).input k d) x - _‖ ≤ _
  rw [array_field hn hk hw ha haw hx d]
  exact hopt hh hDW hw hcal (fun y hy => hmean y (by linarith)) x hx
end Size
end Passive
end
