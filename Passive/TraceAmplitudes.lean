import Passive.PhysAverage

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

namespace TraceAux

/-! # Continuous completion at the origin -/

def complete (f : ℝ → ℂ) (r : ℝ) : ℂ := if r = 0 then 1 else f r

theorem complete_cont {f : ℝ → ℂ} (hf : ∀ r, 0 < r → ContinuousAt f r)
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 1)) : ContinuousOn (complete f) (Ici 0) := by
  intro r hr
  rcases (show 0 ≤ r from hr).eq_or_lt with h|h
  · subst r
    have hc : ContinuousWithinAt (complete f) (Ioi 0) 0 := by
      rw [ContinuousWithinAt, show complete f 0 = 1 by simp [complete]]
      apply hlim.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [complete, if_neg (show 0 < r from hr).ne']
    refine hc.insert.mono ?_
    intro t ht
    rcases (show 0 ≤ t from ht).eq_or_lt with h|h
    · exact Or.inl h.symm
    · exact Or.inr h
  · apply ContinuousAt.continuousWithinAt
    apply (hf r h).congr
    filter_upwards [Ioi_mem_nhds h] with t ht
    rw [complete, if_neg (show 0 < t from ht).ne']

variable (R : Radial n k)

def lead : ℝ → ℂ := complete (fun r => -((r : ℂ)^(n-1) * deriv R.f r))

def companion : ℝ → ℂ :=
  if 3 ≤ n then complete (fun r => ((n : ℂ)-2) * (r : ℂ)^(n-2) * R.f r)
  else fun _ => 1

def remainder (r : ℝ) : ℂ := companion R r - lead R r

theorem lead_cont : ContinuousOn (lead R) (Ici 0) := by
  apply complete_cont
  · intro r hr
    exact (((Complex.continuous_ofReal.pow _).continuousAt).mul
      (dfsmooth R hr).continuousAt).neg
  · simpa using R.nearD.neg

theorem companion_cont : ContinuousOn (companion R) (Ici 0) := by
  unfold companion
  split_ifs with hn
  · exact complete_cont (fun r hr =>
      (continuous_const.mul (Complex.continuous_ofReal.pow _)).continuousAt.mul
      (fsmooth R hr).continuousAt) (R.nearHigh hn)
  · exact continuousOn_const

theorem rem_cont : ContinuousOn (remainder R) (Ici 0) :=
  (companion_cont R).sub (lead_cont R)

@[simp] theorem lead_zero : lead R 0 = 1 := by simp [lead, complete]

@[simp] theorem rem_zero : remainder R 0 = 0 := by
  unfold remainder companion
  split_ifs <;> simp [complete]

def A (b : Ball n) (d : ℝ) : ℂ := lead R (b.radius*d)

def B (b : Ball n) (d : ℝ) : ℂ := remainder R (b.radius*d)

theorem A_cont (b : Ball n) : ContinuousOn (A R b) (Ici 0) :=
  (lead_cont R).comp (continuous_const.mul continuous_id).continuousOn
    (fun _ hr => mul_nonneg b.radius_pos.le hr)

theorem B_cont (b : Ball n) : ContinuousOn (B R b) (Ici 0) :=
  (rem_cont R).comp (continuous_const.mul continuous_id).continuousOn
    (fun _ hr => mul_nonneg b.radius_pos.le hr)

@[simp] theorem A_zero (b : Ball n) : A R b 0 = 1 := by simp [A]

@[simp] theorem B_zero (b : Ball n) : B R b 0 = 0 := by simp [B]

theorem base_nonzero : ∀ᶠ a in 𝓝[>] (0:ℝ), n = 2 → R.f a ≠ 0 := by
  by_cases hn : n = 2
  · filter_upwards [(R.nearTwo hn).eventually_ne one_ne_zero] with a ha _ hz
    exact ha (by rw [hz,zero_div])
  · exact Eventually.of_forall (fun _ h => (hn h).elim)

theorem small {τ : ℝ} (hτ : 0 < τ) :
    ∃ a : ℝ, 0 < a ∧ ∀ b : Ball n, b.radius < a →
      (n = 2 → R.f b.radius ≠ 0) ∧ ∀ d ∈ Icc (0:ℝ) 2, ‖B R b d‖ ≤ τ := by
  obtain ⟨α,hα,hf⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp (base_nonzero R)
  obtain ⟨δ,hδ,hB⟩ := Metric.continuousWithinAt_iff.mp
    (rem_cont R 0 (mem_Ici.mpr le_rfl)) τ hτ
  refine ⟨min α (δ/2),lt_min hα (by positivity),?_⟩
  intro b hb
  obtain ⟨ha,h2⟩ := lt_min_iff.mp hb
  refine ⟨hf (show b.radius ∈ Ioo (0:ℝ) α from ⟨b.radius_pos,ha⟩),?_⟩
  intro d hd
  have hn := mul_nonneg b.radius_pos.le hd.1
  have hl : b.radius*d < δ := by
    nlinarith [mul_le_mul_of_nonneg_left hd.2 b.radius_pos.le]
  have h := hB hn (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hn])
  rw [rem_zero, dist_zero_right] at h
  exact h.le

end TraceAux
end Layer
end Physical
end Passive
end
