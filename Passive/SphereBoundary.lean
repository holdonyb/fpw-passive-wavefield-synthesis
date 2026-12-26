import Passive.SphereMass

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}

namespace Spherical
open scoped Pointwise RealInnerProductSpace

attribute [local instance] compact

theorem weak_meas (x : Point n) : Measurable (weak x) :=
  ((dist_cont x).measurable.pow_const (n-2)).inv

theorem radial_out (v : Sph n) {r : ℝ} (hr : 1 < r) :
    1 < euclidean (r • v.val) := by
  rw [euclidean, Runge.dot_scale, v.property, mul_one,
      Real.sqrt_sq (lt_trans zero_lt_one hr).le]
  exact hr

theorem boundary_mass (hn : 2 ≤ n) (v : Sph n) :
    Integrable (weak v.val) (uniform n) ∧
      (∫ u, weak v.val u ∂uniform n) ≤ 1 := by
  haveI := uniform_prob hn
  let H : ℝ → Sph n → ENNReal := fun r u => ENNReal.ofReal (weak (r • v.val) u)
  have hm (r : ℝ) : Measurable (H r) := (weak_meas _).ennreal_ofReal
  have hlo (u : Sph n) : ENNReal.ofReal (weak v.val u) ≤
      liminf (fun r => H r u) (𝓝[>] 1) := by
    by_cases hz : euclidean (v.val-u.val)^(n-2) = 0
    · simp [weak, hz]
    have hc : ContinuousAt (fun r : ℝ => H r u) 1 := by
      apply ENNReal.continuous_ofReal.continuousAt.comp
      apply ContinuousAt.inv₀
      · apply ContinuousAt.pow
        exact econt.continuousAt.comp
          ((continuousAt_id.smul continuousAt_const).sub continuousAt_const)
      · simpa using hz
    have ht : Tendsto (fun r => H r u) (𝓝[>] 1) (𝓝 (H 1 u)) :=
      hc.mono_left nhdsWithin_le_nhds
    rw [ht.liminf_eq]
    simp [H]
  have hhi : ∀ᶠ r in 𝓝[>] (1:ℝ), (∫⁻ u, H r u ∂uniform n) ≤ ENNReal.ofReal 1 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hx := radial_out v hr
    change (∫⁻ u, ENNReal.ofReal (weak (r • v.val) u) ∂uniform n) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (cint (weak_cont hx))
      (ae_of_all _ (weak_nonneg _)), massW hn hx]
    exact ENNReal.ofReal_le_ofReal (mass_le_one hx)
  have hle : (∫⁻ u, ENNReal.ofReal (weak v.val u) ∂uniform n) ≤ ENNReal.ofReal 1 := by
    refine (lintegral_mono hlo).trans ((lintegral_liminf_le hm).trans ?_)
    exact (liminf_le_liminf hhi).trans_eq (liminf_const _)
  have hnn : 0 ≤ᵐ[uniform n] weak v.val := ae_of_all _ (weak_nonneg _)
  have hme := (weak_meas v.val).aestronglyMeasurable (μ := uniform n)
  refine ⟨⟨hme, (hasFiniteIntegral_iff_ofReal hnn).mpr
    (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hme]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one hle

structure MassBound (μ : Measure (Sph n)) (K : Sph n → ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ K u
  integrable : Integrable K μ
  bound : (∫ u, K u ∂μ) ≤ 1

theorem weak_bound (hn : 2 ≤ n) {x : Point n} (hx : 1 ≤ euclidean x) :
    MassBound (uniform n) (weak x) := by
  haveI := uniform_prob hn
  rcases hx.eq_or_lt with h|h
  · let v : Sph n := ⟨x, by rw [← euclidean_sq, ← h, one_pow]⟩
    obtain ⟨hi,hb⟩ := boundary_mass hn v
    exact ⟨weak_nonneg _, hi,hb⟩
  · exact ⟨weak_nonneg _,cint (weak_cont h),(massW hn h).trans_le (mass_le_one h)⟩

theorem poisson_bound (hn : 2 ≤ n) {x : Point n} (hx : 1 ≤ euclidean x) :
    MassBound (uniform n) (poisson x) := by
  haveI := uniform_prob hn
  rcases hx.eq_or_lt with h|h
  · have eq : poisson x = fun _ => 0 := by
      funext u
      rw [poisson, ← euclidean_sq, ← h]
      simp
    rw [eq]
    exact ⟨fun _ => le_rfl, integrable_zero _ _ _, by simp⟩
  · exact ⟨poisson_nonneg h,cint (poisson_cont h),(massP hn h).trans_le (mass_le_one h)⟩

end Spherical
end Physical
end Passive
end
