import Passive.MovingProfile
import Passive.HoleRadius

/-! A prescribed finite lower bound on the number of balls at the same radius. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Move
open Physical Physical.Layer
open Cavity
variable {n : ℕ} {k : ℝ}

open Equal Size
variable {ρ : ℝ}
variable {X : Type} [TopologicalSpace X] {d : Point n} {H : X → Point n → ℂ}

theorem one_more (hn : 2 ≤ n) (hk : 0 < k) (d : Point n) (hρ : 0 < ρ) :
    FamilyBudget ρ k d (fun (_ : X) _ => 0) 0 1 := by
  refine ⟨le_rfl,fun e he => ⟨0,fun _ _ _ => by simpa using he.le⟩,?_⟩
  intro e he B hB
  let D := singleBall (⟨0,ρ,hρ⟩ : Ball n)
  obtain ⟨C,hc⟩ := (driver D hn hk).tail _ he
  let r := B + ρ + |C| + 1
  let z := r • (Interior.axis hn).val
  have hr : euclidean z = r := by
    rw [escale,Beam.eunit (Interior.axis hn).property,abs_of_pos (show 0 < r by
      unfold r; positivity),mul_one]
  let A := shift D z
  let P := driver A hn hk
  have hA : A.Remote B := by
    intro i
    change B+ρ < euclidean (z+0)
    rw [add_zero,hr]
    unfold r
    linarith [abs_nonneg C]
  have hp : P.Cost B e := by
    intro x hx v w
    have hz : x ∈ A.zone := A.controls hA hx
    have hy : C ≤ euclidean (x-z) := by
      rw [ecomm]
      apply le_trans _ (elower _ _)
      rw [hr]
      unfold r
      linarith [le_abs_self C]
    change ‖(lift A hn hk v).f x - (lift A hn hk w).f x‖ ≤ _
    rw [shift_response hn hk _ _ hz,shift_response hn hk _ _ hz]
    exact hc _ hy v w
  refine ⟨fun _ => A,fun _ => P,shift_family hn hk D continuous_const
    (b := r) (fun _ => hr.le),fun _ => ⟨⟨fun _ => rfl,?_⟩,hA,?_,?_,?_⟩⟩
  · intro i j hij
    exact (hij (Subsingleton.elim (α := Unit) i j)).elim
  · exact Fintype.card_unit.ge
  · simpa using hp
  intro x hx
  have hy := hp x hx (A.input k d) 0
  rw [P.zero _ (A.controls hA hx),sub_zero,sub_zero] at hy
  rw [sub_zero]
  exact hy.trans (mul_le_of_le_one_right he.le (A.inputNorm _ _))

theorem Mobile.pad (hn : 2 ≤ n) (hk : 0 < k) (hρ : 0 < ρ) (h : Mobile ρ k d H) :
    ∃ c, ∀ p : ℕ, FamilyBudget ρ k d H c p := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun p => ?_⟩
  induction p with
  | zero => exact hc
  | succ p ih =>
    simpa only [add_zero] using ih.add hn hk (one_more (X := X) hn hk d hρ)
end Move
end Passive
end
