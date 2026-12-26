import Passive.Synthesis

/-! Smooth logarithmic cutoff with uniformly small scaled derivative.
It is identically zero at and near every nonpositive argument. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n m : ℕ} {k : ℝ} {d : Point n} {K : Set (Point n)}

open Real (smoothTransition)
variable {s t C : ℝ}

lemma transition_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ y, deriv smoothTransition y ≤ C := by
  have h : ContDiff ℝ 1 smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn
    (h.continuous_deriv le_rfl).continuousOn
  have hp := zero_lt_one.trans_le (le_max_left 1 C)
  refine ⟨_,hp,fun y => ?_⟩
  rcases lt_or_ge y 0 with hy|hy
  · have he : smoothTransition =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
    simpa only [he.deriv_eq,deriv_const'] using hp.le
  rcases le_or_gt y 1 with hy'|hy'
  · exact (le_abs_self _).trans ((hC y ⟨hy,hy'⟩).trans (le_max_right _ _))
  have he : smoothTransition =ᶠ[𝓝 y] (fun _ => 1) := by
    filter_upwards [Ioi_mem_nhds hy'] with z hz
    exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
  rw [he.deriv_eq,deriv_const']
  exact hp.le

def shield (t s : ℝ) : ℝ :=
  if 0 < s then smoothTransition (1 + t * Real.log s) else 0

lemma shield_range (t s : ℝ) : shield t s ∈ Icc (0:ℝ) 1 := by
  unfold shield
  split
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · exact ⟨le_rfl,zero_le_one⟩

lemma shield_zero (ht : 0 < t) (hs : s ≤ Real.exp (-1/t)) : shield t s = 0 := by
  rw [shield]
  split
  next h =>
    apply Real.smoothTransition.zero_of_nonpos
    linarith [(le_div_iff₀' ht).mp ((Real.log_le_iff_le_exp h).mpr hs)]
  · rfl

lemma shield_near (ht : 0 < t) (hs : s ≤ 0) :
    shield t =ᶠ[𝓝 s] fun _ => 0 := by
  filter_upwards [Iio_mem_nhds (hs.trans_lt (Real.exp_pos (-1/t)))] with z hz
  exact shield_zero ht (le_of_lt hz)

lemma shield_eq (t : ℝ) (hs : 0 < s) :
    shield t =ᶠ[𝓝 s] (fun z => smoothTransition (1 + t * Real.log z)) := by
  filter_upwards [Ioi_mem_nhds hs] with z hz
  exact if_pos hz

lemma shield_c1 (ht : 0 < t) : ContDiff ℝ 1 (shield t) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases le_or_gt s 0 with hs|hs
  · exact contDiffAt_const.congr_of_eventuallyEq (shield_near ht hs)
  refine ContDiffAt.congr_of_eventuallyEq ?_ (shield_eq t hs)
  have h : ContDiff ℝ 1 smoothTransition := Real.smoothTransition.contDiff
  exact h.contDiffAt.comp s (contDiffAt_const.add
    (contDiffAt_const.mul (contDiffAt_id.log hs.ne')))

lemma shield_rate (ht : 0 < t) (hc : 0 < C) (hC : ∀ y, deriv smoothTransition y ≤ C)
    (s : ℝ) :
    0 ≤ deriv (shield t) s ∧ s * deriv (shield t) s ≤ C*t := by
  rcases le_or_gt s 0 with hs|hs
  · rw [(shield_near ht hs).deriv_eq,deriv_const']
    simpa using (mul_pos hc ht).le
  have h : ContDiff ℝ 1 smoothTransition := Real.smoothTransition.contDiff
  have hh := (h.differentiable one_ne_zero (1+t*Real.log s)).hasDerivAt.comp s
    (((Real.hasDerivAt_log hs.ne').const_mul t).const_add 1)
  rw [(hh.congr_of_eventuallyEq (shield_eq t hs)).deriv]
  have hnn : 0 ≤ deriv smoothTransition (1+t*Real.log s) :=
    Real.smoothTransition.monotone.deriv_nonneg
  constructor
  · positivity
  convert mul_le_mul_of_nonneg_right (hC (1+t*Real.log s)) ht.le using 1 <;> try rfl
  field_simp

lemma shield_limit (hs : 0 < s) :
    Tendsto (fun t => shield t s) (𝓝[>] 0) (𝓝 1) := by
  have he : Tendsto (fun t : ℝ => 1 + t * Real.log s) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const (Real.log s))).const_add 1
  have h := (Real.smoothTransition.continuous.tendsto _).comp he
  simpa [shield,hs,Function.comp_def,Real.smoothTransition.one_of_one_le] using h

end Conservation
end Passive
end
