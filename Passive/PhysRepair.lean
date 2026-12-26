import Passive.PhysRig
import Mathlib.Topology.MetricSpace.Contracting

/-! Exact solution of the trace equation by contraction on continuous boundary data. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

namespace Driver

variable {A : Rig n} {δ B M e : ℝ} (L : Driver A k)

/-- Invert a trace map close to the identity on the whole continuous
boundary space. The bound records the first-order loss, not just a fixed factor. -/
theorem inverse (hd : 0 ≤ δ) (hs : δ ≤ 1/2) (h : L.Defect δ) :
    ∃ g : A.Input → A.Input, g 0 = 0 ∧
      (∀ v, (L.lift (g v)).edge = v) ∧
      (∀ v w, ‖g v-g w‖ ≤ (1+2*δ)*‖v-w‖) ∧
      ∀ v, ‖g v-v‖ ≤ 2*δ*‖v‖ := by
  let F (v w : A.Input) := v + L.residual w
  have hc (v : A.Input) : ContractingWith ⟨δ,hd⟩ (F v) := by
    refine ⟨show δ < 1 by linarith,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    unfold F
    rw [dist_eq_norm,dist_eq_norm,add_sub_add_left_eq_sub]
    exact h x y
  let g (v : A.Input) := ContractingWith.fixedPoint (F v) (hc v)
  have hg (v : A.Input) : v + L.residual (g v) = g v := (hc v).fixedPoint_isFixedPt
  have h0 : g 0 = 0 := ((hc 0).fixedPoint_unique
    (show Function.IsFixedPt (F 0) 0 by
      change 0 + L.residual 0 = 0
      rw [L.resZero,add_zero])).symm
  have hv (v w : A.Input) : ‖g v-g w‖ ≤ (1+2*δ)*‖v-w‖ := by
    have he : g v-g w = (v-w) + (L.residual (g v) - L.residual (g w)) := by
      rw [sub_add_sub_comm,hg,hg]
    have hi : ‖g v-g w‖ ≤ ‖v-w‖ + δ*‖g v-g w‖ :=
      (congrArg norm he).trans_le <| (norm_add_le _ _).trans (add_le_add_right (h (g v) (g w)) _)
    have ht : ‖g v-g w‖ ≤ 2*‖v-w‖ := by nlinarith [norm_nonneg (g v-g w)]
    linarith [mul_le_mul_of_nonneg_left ht hd]
  refine ⟨g,h0,?_,hv,?_⟩
  · intro v
    have he := hg v
    unfold residual at he
    exact sub_eq_zero.mp (by
      rw [← sub_eq_zero] at he
      linear_combination -he)
  · intro v
    have he : g v-v = L.residual (g v) := by rw [← eq_sub_iff_add_eq'.mpr (hg v)]
    have hi := hv v 0
    rw [h0,sub_zero,sub_zero] at hi
    have ht := h (g v) 0
    rw [L.resZero,sub_zero,sub_zero] at ht
    rw [he]
    have hh : ‖g v‖ ≤ 2*‖v‖ := by nlinarith [norm_nonneg v]
    linarith [mul_le_mul_of_nonneg_left hh hd]

theorem solve {d : Point n} {H : Point n → ℂ}
    (hd : 0 ≤ δ) (hs : δ ≤ 1/2) (hM : 0 ≤ M)
    (h : L.Defect δ) (hc : L.Cost B M) (he : L.Realizes d H B e) :
    ∃ Q : Driver A k, Q.Exact ∧ Q.Cost B (M*(1+2*δ)) ∧ Q.Realizes d H B (e+M*(2*δ)) := by
  obtain ⟨g,h0,hg,hl,hg'⟩ := L.inverse hd hs h
  let Q : Driver A k := {
    lift := fun v => L.lift (g v)
    zero := fun x hx => by rw [h0,L.zero x hx]
    zeroEdge := hg 0
    tail := by
      intro ε hε
      have hp : 0 < 1+2*δ := by positivity
      obtain ⟨R,hR⟩ := L.tail _ (div_pos hε hp)
      refine ⟨R,fun x hx v w => (hR x hx (g v) (g w)).trans ?_⟩
      exact (mul_le_mul_of_nonneg_left (hl v w) (div_pos hε hp).le).trans_eq
        (by rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'])
  }
  refine ⟨Q,hg,fun x hx v w => ?_,fun x hx => ?_⟩
  · apply (hc x hx (g v) (g w)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl _ _) hM
  · let v := A.input k d
    have ht : ‖g v-v‖ ≤ 2*δ :=
      (hg' v).trans (mul_le_of_le_one_right (by positivity) (A.inputNorm _ _))
    rw [add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((L.lift v).f x) _).trans
      (add_le_add ((hc x hx (g v) v).trans (mul_le_mul_of_nonneg_left ht hM)) (he x hx))

theorem Cost.mono {M' : ℝ} {L : Driver A k} (h : L.Cost B M) (hM : M ≤ M') :
    L.Cost B M' := fun x hx v w =>
  (h x hx v w).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))

theorem Realizes.mono {d : Point n} {H : Point n → ℂ} {e' : ℝ} {L : Driver A k}
    (h : L.Realizes d H B e) (he : e ≤ e') : L.Realizes d H B e' :=
  fun x hx => (h x hx).trans he

end Driver

end Layer
end Physical
end Passive
end
