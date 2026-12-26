import Passive.PhysRadiation

/-! The incident boundary data and an invertible small-radius scale. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

theorem rimCont (b : Ball n) : Continuous (rim b) := by unfold rim; fun_prop

def drive (k : ℝ) (d : Point n) (b : Ball n) : Density n :=
  ⟨fun u => -planeWave k d (rim b u.val),
    ((planeWave_contDiff k d).continuous.comp ((rimCont b).comp continuous_subtype_val)).neg⟩

theorem driveNorm (k : ℝ) (d : Point n) (b : Ball n) : ‖drive k d b‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro u
  change ‖-planeWave k d (rim b u.val)‖ ≤ 1
  rw [norm_neg,planeNorm]

def cap (n : ℕ) (a : ℝ) : ℝ :=
  if n=2 then (-Real.log a)⁻¹ else ((n:ℝ)-2) * a^(n-2)

theorem capPos (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) (ha' : a < 1) : 0 < cap n a := by
  unfold cap
  split
  · exact inv_pos.mpr (neg_pos.mpr (Real.log_neg ha ha'))
  · have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
    exact mul_pos (sub_pos.mpr hn') (pow_pos ha _)

theorem capZero (hn : 2 ≤ n) : cap n 0 = 0 := by
  unfold cap
  split
  · simp
  · rw [zero_pow (show n-2 ≠ 0 by omega),mul_zero]

theorem capSmall (hn : 2 ≤ n) {a₀ : ℝ} (ha : 0 < a₀) :
    ∃ q : ℝ, 0 < q ∧ ∀ t : ℝ, 0 < t → t < q →
      ∃ a : ℝ, 0 < a ∧ a < a₀ ∧ cap n a = t := by
  let b := min a₀ 1 / 2
  have hb : 0 < b := half_pos (lt_min ha one_pos)
  have h₁ : b < a₀ := (half_lt_self (lt_min ha one_pos)).trans_le (min_le_left _ _)
  have h₂ : b < 1 := (half_lt_self (lt_min ha one_pos)).trans_le (min_le_right _ _)
  have hc : ContinuousOn (cap n) (Icc 0 b) := by
    by_cases he : n=2
    · subst n
      intro x hx
      rcases hx.1.eq_or_lt with hx0|hx0
      · subst x
        have ht : ContinuousWithinAt (cap 2) (Ioi 0) 0 := by
          rw [ContinuousWithinAt,capZero le_rfl]
          unfold cap
          simp only [if_true]
          exact tendsto_inv_atTop_zero.comp
            (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
        apply (continuousWithinAt_insert_self.mpr ht).mono
        intro t ht
        exact ht.1.eq_or_lt.imp Eq.symm id
      · have he' : ContinuousAt (cap 2) x := by
          unfold cap
          simp only [if_true]
          exact (Real.continuousAt_log hx0.ne').neg.inv₀
            (neg_ne_zero.mpr (Real.log_neg hx0 (hx.2.trans_lt h₂)).ne)
        exact he'.continuousWithinAt
    · unfold cap
      simp only [if_neg he]
      fun_prop
  refine ⟨_,capPos hn hb h₂,fun t ht hq => ?_⟩
  obtain ⟨a,ha',hat⟩ := intermediate_value_Icc hb.le hc
    (show t ∈ Icc (cap n 0) (cap n b) from ⟨(capZero hn).trans_le ht.le,hq.le⟩)
  refine ⟨a,lt_of_le_of_ne ha'.1 ?_,ha'.2.trans_lt h₁,hat⟩
  intro he
  rw [← he,capZero hn] at hat
  exact ht.ne hat

end Layer
end Physical
end Passive
end
