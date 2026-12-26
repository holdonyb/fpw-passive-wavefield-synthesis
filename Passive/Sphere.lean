import Passive.SphereLayer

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

/-! # The jump, the weak remainder and the original interface -/

theorem error_eq (μ : Measure (Sph n)) (B : ℝ → ℂ) (φ : Sph n → ℂ) (v : Sph n) :
    traceError μ B φ v = ∫ u, layer weak (amp B φ) v.val u ∂μ := by
  unfold traceError
  apply integral_congr_ae
  apply ae_of_all
  intro u
  simp only [layer, weak, amp, sep, Complex.ofReal_inv, Complex.ofReal_pow, div_eq_mul_inv]
  ring

theorem error_lim (hn : 2 ≤ n) {B : ℝ → ℂ} {φ : Sph n → ℂ}
    (hB : ContinuousOn B (Ici 0)) (h0 : B 0 = 0) (hφ : Continuous φ) (v : Sph n) :
    Tendsto (fun x => ∫ u, layer weak (amp B φ) x u ∂uniform n)
      (𝓝[{x | 1 ≤ euclidean x}] v.val) (𝓝 (traceError (uniform n) B φ v)) := by
  haveI := uniform_prob hn
  rw [error_eq]
  refine layer_limit (amp_cont hB hφ) v ?_ (off_diag_weak v) (weak_bound hn)
  simp [amp, sep_self, h0]

theorem error_continuous (hn : 2 ≤ n) {B : ℝ → ℂ} {φ : Sph n → ℂ}
    (hB : ContinuousOn B (Ici 0)) (h0 : B 0 = 0) (hφ : Continuous φ) :
    Continuous (traceError (uniform n) B φ) := by
  rw [continuous_iff_continuousAt]
  intro v
  have hv : Tendsto (fun u : Sph n => u.val) (𝓝 v)
      (𝓝[{x | 1 ≤ euclidean x}] v.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
      Eventually.of_forall (fun u => (sph_unit u).ge)⟩
  exact ((error_lim hn hB h0 hφ v).comp hv).congr
    (fun u => (error_eq (uniform n) B φ u).symm)

theorem error_le (hn : 2 ≤ n) {B : ℝ → ℂ} {φ : Sph n → ℂ}
    (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hB : ∀ r ∈ Icc (0:ℝ) 2, ‖B r‖ ≤ C) (hφ : ∀ u, ‖φ u‖ ≤ M) (v : Sph n) :
    ‖traceError (uniform n) B φ v‖ ≤ C*M := by
  have hb := weak_bound hn (sph_unit v).ge
  rw [error_eq]
  refine (norm_integral_le_of_norm_le (hb.integrable.mul_const (C*M))
    (ae_of_all _ fun u => ?_)).trans ?_
  · have hd : sep (v.val,u) ∈ Icc (0:ℝ) 2 := by
      refine ⟨nonneg _, (sub_upper v.val u.val).trans ?_⟩
      rw [sph_unit, sph_unit]
      norm_num
    simp only [layer, amp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hb.nonneg u)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hB _ hd) (hφ u) (norm_nonneg _) hC) (hb.nonneg u)
  · rw [integral_mul_const]
    exact mul_le_of_le_one_left (mul_nonneg hC hM) hb.bound

theorem poisson_lim (hn : 2 ≤ n) {A : ℝ → ℂ} {φ : Sph n → ℂ}
    (hA : ContinuousOn A (Ici 0)) (hφ : Continuous φ) (v : Sph n) :
    Tendsto (fun x => ∫ u, layer poisson (amp A φ) x u ∂uniform n)
      (𝓝[{x | 1 < euclidean x}] v.val) (𝓝 (A 0 * φ v)) := by
  haveI := uniform_prob hn
  let c := A 0 * φ v
  let J := fun p => amp A φ p - c
  have hJ : Continuous J := (amp_cont hA hφ).sub continuous_const
  have h0 : J (v.val,v) = 0 := by simp [J,amp,sep_self,c]
  have hlim := layer_limit hJ v h0 (off_diag_poisson v) (poisson_bound hn)
  have hz : (∫ u, layer poisson J v.val u ∂uniform n) = 0 := by
    simp [layer, poisson, v.property]
  rw [hz] at hlim
  have hlim' := hlim.mono_left
    (nhdsWithin_mono v.val (show {x : Point n | 1 < euclidean x} ⊆ {x | 1 ≤ euclidean x}
      from fun x h => (show 1 < euclidean x from h).le))
  have hm : Tendsto (fun x : Point n => (((euclidean x)⁻¹)^(n-2) : ℝ))
      (𝓝 v.val) (𝓝 1) := by
    simpa [sph_unit] using ((econt.continuousAt (x := v.val)).tendsto.inv₀
      (by simp [sph_unit])).pow (n-2)
  have htot := hlim'.add ((hm.ofReal.mul_const c).mono_left nhdsWithin_le_nhds)
  rw [Complex.ofReal_one,one_mul,zero_add] at htot
  apply htot.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 1 < euclidean x at hx
  have hi := poisson_bound hn hx.le
  have hi' : Integrable (fun u => (poisson x u : ℂ)*c) (uniform n) :=
    (hi.integrable.ofReal (𝕜 := ℂ)).mul_const c
  rw [← massP hn hx, ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_add (layer_integrable hJ hi) hi']
  apply integral_congr_ae
  apply ae_of_all
  intro u
  unfold layer J
  ring

theorem trace_lim (hn : 2 ≤ n) {A B : ℝ → ℂ} {φ : Sph n → ℂ}
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (h0 : B 0 = 0) (hφ : Continuous φ) (v : Sph n) :
    Tendsto (fun x => ∫ u, traceKernel A B x u * φ u ∂uniform n)
      (𝓝[{x | 1 < euclidean x}] v.val)
      (𝓝 (A 0 * φ v + traceError (uniform n) B φ v)) := by
  have hW := (error_lim hn hB h0 hφ v).mono_left
    (nhdsWithin_mono v.val (show {x : Point n | 1 < euclidean x} ⊆ {x | 1 ≤ euclidean x}
      from fun x h => (show 1 < euclidean x from h).le))
  apply ((poisson_lim hn hA hφ v).add hW).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 1 < euclidean x at hx
  rw [← integral_add (layer_integrable (amp_cont hA hφ) (poisson_bound hn hx.le))
    (layer_integrable (amp_cont hB hφ) (weak_bound hn hx.le))]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  simp only [traceKernel, layer, amp, sep, weak, Complex.ofReal_inv, Complex.ofReal_pow,
    div_eq_mul_inv]
  ring

end Spherical

/-- Uniformly distributed directions provide the exterior Poisson jump and
the weak remainder for every ambient dimension at least two. -/
theorem exists_sphere {n : ℕ} (hn : 2 ≤ n) : Nonempty (SphereData n) := by
  exact ⟨{
    μ := Spherical.uniform n
    prob := Spherical.uniform_prob hn
    trace := fun _ _ _ hA hB h0 hφ v => Spherical.trace_lim hn hA hB h0 hφ v
    error_cont := fun _ _ hB h0 hφ => Spherical.error_continuous hn hB h0 hφ
    error_bound := fun _ _ _ _ _ C M hC hM hB hφ v =>
      Spherical.error_le hn C M hC hM hB hφ v
  }⟩

end Physical
end Passive
end
