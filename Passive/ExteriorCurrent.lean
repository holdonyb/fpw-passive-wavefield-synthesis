import Passive.Conservation

/-! Apply the current identity to an actual exterior Helmholtz field with zero trace. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n m : ℕ} {k : ℝ} {d : Point n} {K : Set (Point n)}

variable {x : Point n} {u : Point n → ℂ} {p : Point n → ℝ}

variable {c : Configuration n} {Ω : Set (Point n)}

lemma inside_ext (hΩ : IsOpen Ω) (hx : x ∈ Ω) (u : Point n → ℂ) :
    Ω.indicator u =ᶠ[𝓝 x] u := by
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact indicator_of_mem hy _

lemma outside_cont {Ω : Set (Point n)} (hx : x ∉ Ω)
    (hz : u x = 0) (hf : ContinuousWithinAt u Ω x) :
    ContinuousAt (Ω.indicator u) x := by
  have h1 := hf.congr (g := Ω.indicator u) (fun _ h => indicator_of_mem h _)
    (by rw [indicator_of_notMem hx,hz])
  have h2 : ContinuousWithinAt (Ω.indicator u) Ωᶜ x :=
    (continuousWithinAt_const (b := (0:ℂ))).congr
      (fun _ h => indicator_of_notMem h _) (indicator_of_notMem hx _)
  exact (h1.union h2).continuousAt (by simp)

lemma zero_extension (hu : ContDiffOn ℝ 2 u (exterior c)) (h : SoundSoft c u) :
    Continuous ((exterior c).indicator u) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ exterior c
  · exact (hu.continuousOn.continuousAt ((exterior_open c).mem_nhds hx)).congr_of_eventuallyEq
      (inside_ext (exterior_open c) hx u)
  have hm : x ∈ c.carrier := not_not.mp hx
  obtain ⟨a,ha,ha'⟩ := mem_iUnion₂.mp hm
  change euclidean (x-a.center) ≤ a.radius at ha'
  rcases ha'.eq_or_lt with he|he
  · exact outside_cont hx (h a ha x he).1 (h a ha x he).2
  have hv : Continuous (fun y => euclidean (y-a.center)) :=
    Physical.Layer.econt.comp (continuous_id.sub continuous_const)
  apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt hv continuous_const).mem_nhds he] with y hy
  have hm : y ∈ c.carrier := mem_iUnion₂.mpr ⟨a,ha,le_of_lt hy⟩
  exact indicator_of_notMem (show y ∉ exterior c from fun h => h hm) _

theorem free_extension (hu : ContDiffOn ℝ 2 u (exterior c))
    (he : HelmholtzEquation k u (exterior c)) (h : SoundSoft c u) :
    Free k ((exterior c).indicator u) := by
  have hx (x : Point n) (hne : (exterior c).indicator u x ≠ 0) : x ∈ exterior c := by
    by_contra ht
    exact hne (indicator_of_notMem ht _)
  refine ⟨zero_extension hu h,?_,?_⟩
  · exact fun x hz =>
      (hu.contDiffAt ((exterior_open c).mem_nhds (hx x hz))).congr_of_eventuallyEq
        (inside_ext (exterior_open c) (hx x hz) u)
  · exact fun x hz => (Runge.operator_congr k (inside_ext (exterior_open c)
      (hx x hz) u)).trans (he x (hx x hz))

/-- The test function is locally constant outside the open equation domain. -/
def FlatOff (p : Point n → ℝ) (Ω : Set (Point n)) : Prop :=
  ∀ x ∉ Ω, ∃ a : ℝ, p =ᶠ[𝓝 x] fun _ => a

lemma current_off (hf : FlatOff p Ω) (hx : x ∉ Ω) (u : Point n → ℂ) :
    current p u =ᶠ[𝓝 x] fun _ => 0 := by
  obtain ⟨a,ha⟩ := hf x hx
  filter_upwards [ha.fderiv (𝕜 := ℝ)] with y hy
  simp [current,grad,hy]

lemma current_congr {v : Point n → ℂ} (he : u =ᶠ[𝓝 x] v) (p : Point n → ℝ) :
    current p u x = current p v x := by
  simp only [current,directionalDerivative,he.eq_of_nhds,(he.fderiv (𝕜 := ℝ)).eq_of_nhds]

lemma current_at (hp : ContDiffAt ℝ 2 p x) (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (current p u) x := by
  have hr := hu.of_le (by norm_num : 1 ≤ (2 : ℕ∞ω))
  have hw := hp.of_le (by norm_num : 1 ≤ (2 : ℕ∞ω))
  unfold current
  apply ContDiffAt.sum
  intro i _
  have h : ContDiffAt ℝ 1 (fun y => star (u y) * directionalDerivative i u y) x :=
    (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp x hr).mul (dir_c1 hu i)
  exact ((contDiffAt_const.mul hw).mul (grad_c1 hp i)).mul
    (Complex.imCLM.contDiff.contDiffAt.comp x h)

lemma current_continuous (hp : ContDiff ℝ 2 p) (hf : FlatOff p Ω)
    (ho : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    Continuous (current p u) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact (current_at hp.contDiffAt (hu.contDiffAt (ho.mem_nhds hx))).continuousAt
  exact continuousAt_const.congr_of_eventuallyEq (current_off hf hx u)

lemma current_compact (hc : HasCompactSupport p) (u : Point n → ℂ) :
    HasCompactSupport (current p u) := by
  refine hc.mono ?_
  intro x hx hz
  exact hx (by simp [current,hz])

theorem exterior_current (hp : ContDiff ℝ 2 p) (hc : HasCompactSupport p)
    (hf : FlatOff p (exterior c)) (hu : ContDiffOn ℝ 2 u (exterior c))
    (he : HelmholtzEquation k u (exterior c)) (h : SoundSoft c u) :
    Integrable (current p u) ∧ (∫ x, current p u x) = 0 := by
  have hi := (current_continuous hp hf (exterior_open c) hu).integrable_of_hasCompactSupport
    (μ := volume) (current_compact hc u)
  refine ⟨hi,?_⟩
  have hq : current p u = current p ((exterior c).indicator u) := by
    ext x
    by_cases hx : x ∈ exterior c
    · exact (current_congr (inside_ext (exterior_open c) hx u) p).symm
    exact (current_off hf hx u).eq_of_nhds.trans (current_off hf hx _).eq_of_nhds.symm
  rw [hq] at hi ⊢
  exact current_zero hp hc (free_extension hu he h) hi

end Conservation
end Passive
end
