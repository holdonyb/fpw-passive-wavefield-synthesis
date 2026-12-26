import Passive.BoundedResponse
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! Uniform evaluation estimates, including the full rate of decay at spatial infinity. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Cavity
open Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

variable (A : Rig n) (hn : 2 ≤ n) (hk : 0 < k)
variable {K : Set (Point n)}

/-- A Lipschitz estimate on any compact subset of the exterior.
The evaluation acts on the full space of continuous data. -/
theorem compact_bound (hK : IsCompact K) (hs : K ⊆ A.zone) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, ∀ v w,
    ‖(lift A hn hk v).f x - (lift A hn hk w).f x‖ ≤ M * ‖v-w‖ := by
  let L := fun x : K => evaluate A hn hk ⟨x.val,hs x.property⟩
  have hb (g : A.Input) : ∃ C, ∀ x, ‖L x g‖ ≤ C := by
    have hc : ContinuousOn (lift A hn hk g).f K :=
      fun x hx => ((lift A hn hk g).smooth _ (hs hx)).smooth.continuousAt.continuousWithinAt
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc
    exact ⟨C,fun x => hC _ x.property⟩
  obtain ⟨C,hC⟩ := banach_steinhaus (g := L) hb
  refine ⟨|C|+1,by positivity,fun x hx v w => ?_⟩
  let y : K := ⟨x,hx⟩
  change ‖L y v - L y w‖ ≤ _
  rw [← map_sub]
  exact ((L y).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((hC y).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _))

lemma point_decay {B : ℝ} (hB : ∀ x, B ≤ euclidean x → x ∈ A.zone) (g : A.Input) :
    ∃ C, ∀ x, B ≤ euclidean x → wt x * ‖(lift A hn hk g).f x‖ ≤ C := by
  obtain ⟨M,h⟩ := lift_fast A hn hk g
  obtain ⟨T,hT⟩ := farCriterion.mp h
  let H := {x : Point n | B ≤ euclidean x}
  have hc : IsCompact (region n T ∩ H) :=
    (regcompact n T).inter_right (isClosed_le continuous_const econt)
  have hf : ContinuousOn (lift A hn hk g).f (region n T ∩ H) :=
    fun x hx => ((lift A hn hk g).smooth _ (hB x hx.2)).smooth.continuousAt.continuousWithinAt
  have hw : Continuous (wt (n := n)) :=
    (Real.continuous_rpow_const (spreadPos hn).le).comp econt
  obtain ⟨N,hN⟩ := hc.exists_bound_of_continuousOn (hw.continuousOn.mul hf.norm)
  refine ⟨max M N,fun x hx => ?_⟩
  rcases le_total T (euclidean x) with ht|ht
  · exact le_max_of_le_left (hT x ht)
  · exact le_max_of_le_right ((Real.le_norm_self _).trans (hN x ⟨ht,hx⟩))

theorem uniform_decay :
    ∃ M : ℝ, ∀ᶠ x in infinityE n, ∀ g,
      wt x * ‖(lift A hn hk g).f x‖ ≤ M * ‖g‖ := by
  obtain ⟨B,hB⟩ := farCriterion.mp A.eventuallyZone
  let H := {x : Point n | B ≤ euclidean x}
  let L := fun x : H => (wt x.val : ℂ) • evaluate A hn hk ⟨x.val,hB _ x.property⟩
  have he (x : H) (g : A.Input) : ‖L x g‖ = wt x.val * ‖(lift A hn hk g).f x.val‖ := by
    simp only [L,smul_apply,evaluate_apply,smul_eq_mul,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg (wt_nonneg x.val)]
  have hb (g : A.Input) : ∃ C, ∀ x, ‖L x g‖ ≤ C := by
    obtain ⟨C,hC⟩ := point_decay A hn hk hB g
    exact ⟨C,fun x => (he x g).trans_le (hC _ x.property)⟩
  obtain ⟨C,hC⟩ := banach_steinhaus (g := L) hb
  refine ⟨C,farCriterion.mpr ⟨B,fun x hx g => ?_⟩⟩
  let y : H := ⟨x,hx⟩
  exact (he y g).symm.trans_le (((L y).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)))

lemma response_zero (x : Point n) (hx : x ∈ A.zone) :
    (lift A hn hk 0).f x = 0 := map_zero (evaluate A hn hk ⟨x,hx⟩)

lemma response_tail (δ : ℝ) (hδ : 0 < δ) :
    ∃ B, ∀ x, B ≤ euclidean x → ∀ v w, ‖(lift A hn hk v).f x - (lift A hn hk w).f x‖ ≤
      δ * ‖v-w‖ := by
  obtain ⟨M,hM⟩ := uniform_decay A hn hk
  have ht : Tendsto wt (infinityE n) atTop := (tendsto_rpow_atTop (spreadPos hn)).comp goFar
  apply farCriterion.mp
  filter_upwards [A.eventuallyZone,hM,ht.eventually (eventually_ge_atTop (M/δ)),
    ht.eventually (eventually_gt_atTop 0)] with x hx hm hh hp v w
  have he : (lift A hn hk v).f x - (lift A hn hk w).f x = (lift A hn hk (v-w)).f x :=
    (map_sub (evaluate A hn hk ⟨x,hx⟩) v w).symm
  rw [he]
  apply le_of_mul_le_mul_left _ hp
  rw [←mul_assoc]
  exact (hm _).trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hh) (norm_nonneg _))

/-- A true driver for any preassigned geometry. -/
def driver : Driver A k where
  lift := lift A hn hk
  zero := response_zero A hn hk
  zeroEdge := lift_edge A hn hk _
  tail := response_tail A hn hk

lemma driver_exact : (driver A hn hk).Exact := lift_edge A hn hk
end Cavity
end Passive
end
