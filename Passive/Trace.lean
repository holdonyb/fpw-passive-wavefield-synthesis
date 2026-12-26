import Passive.TraceGeometry

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

namespace TraceAux

theorem avg_ident (hn : 2 ≤ n) (R : Radial n k) (S : SphereData n) (φ : Density n)
    {b : Ball n} {x : Point n} (hx : x ∈ outside b) :
    avg S φ (surface R b) x =
      (∫ u : Sph n, traceKernel (A R b) (B R b) (coord b x) u * φ u ∂S.μ) +
        correction R b x * ∫ u : Sph n, φ u ∂S.μ := by
  have h1 : Integrable (fun u : Sph n => φ u • surface R b (x,u.val)) S.μ :=
    cInt S (φ.continuous.smul ((surfaceFamily R b).cont hx))
  have h2 := (cInt S φ.continuous).const_mul (correction R b x)
  rw [← sub_eq_iff_eq_add, avg, ← integral_const_mul, ← integral_sub h1 h2]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  simp only [smul_eq_mul, surface, free_ident R hn hx]
  ring

end TraceAux

/-- The boundary density is defined at every positive radius.
The central pole must have a nonzero denominator for its exterior interpretation. -/
def imprint (R : Radial n k) (S : SphereData n) (b : Ball n) (φ : Density n) : Density n :=
  ⟨fun v => φ v + traceError S.μ (TraceAux.B R b) φ v,
   φ.continuous.add (S.error_cont _ _ (TraceAux.B_cont R b) (TraceAux.B_zero R b) φ.continuous)⟩

theorem imprint_limit (hn : 2 ≤ n) (R : Radial n k) (S : SphereData n)
    (b : Ball n) (hb : n = 2 → R.f b.radius ≠ 0)
    (φ : Density n) (u : Sph n) :
    Tendsto (avg S φ (surface R b)) (𝓝[outside b] (rim b u.val))
      (𝓝 (imprint R S b φ u)) := by
  have ht := (S.trace _ _ _ (TraceAux.A_cont R b) (TraceAux.B_cont R b)
    (TraceAux.B_zero R b) φ.continuous u).comp (TraceAux.coord_lim b u)
  have hc := (TraceAux.correction_lim R b hb u).mul_const (∫ v, φ v ∂S.μ)
  have he := ht.add hc
  rw [TraceAux.A_zero, one_mul, zero_mul, add_zero] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx using (TraceAux.avg_ident hn R S φ hx).symm

theorem imprint_zero (R : Radial n k) (S : SphereData n) (b : Ball n) :
    imprint R S b 0 = 0 := by
  ext u : 1
  simp [imprint, traceError]

theorem imprint_sub (hn : 2 ≤ n) (R : Radial n k) (S : SphereData n)
    (b : Ball n) (hb : n = 2 → R.f b.radius ≠ 0) (φ ψ : Density n) :
    imprint R S b φ - imprint R S b ψ = imprint R S b (φ-ψ) := by
  ext u : 1
  haveI := TraceAux.ext_ne b u
  rw [ContinuousMap.sub_apply]
  have hlim := (imprint_limit hn R S b hb φ u).sub (imprint_limit hn R S b hb ψ u)
  have hsub : (fun x => avg S φ (surface R b) x - avg S ψ (surface R b) x) =ᶠ[
      𝓝[outside b] (rim b u.val)] avg S (φ-ψ) (surface R b) := by
    filter_upwards [self_mem_nhdsWithin] with x hx using
      (surfaceFamily R b).avgSub S φ hx ψ
  exact tendsto_nhds_unique (hlim.congr' hsub) (imprint_limit hn R S b hb (φ-ψ) u)

theorem imprint_small (hn : 2 ≤ n) (R : Radial n k) (S : SphereData n)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ a : ℝ, 0 < a ∧ ∀ b : Ball n, b.radius < a →
      (n = 2 → R.f b.radius ≠ 0) ∧ imprint R S b 0 = 0 ∧
      ∀ φ ψ : Density n, ‖(imprint R S b φ - φ) - (imprint R S b ψ - ψ)‖ ≤ τ * ‖φ-ψ‖ := by
  obtain ⟨a,ha,hB⟩ := TraceAux.small R hτ
  refine ⟨a,ha,?_⟩
  intro b hb
  obtain ⟨hf,he⟩ := hB b hb
  refine ⟨hf,imprint_zero R S b,?_⟩
  intro φ ψ
  rw [show (imprint R S b φ - φ) - (imprint R S b ψ - ψ) =
      (imprint R S b φ - imprint R S b ψ) - (φ-ψ) by abel,
    imprint_sub hn R S b hf]
  apply (ContinuousMap.norm_le _ (mul_nonneg hτ.le (norm_nonneg _))).mpr
  intro v
  rw [ContinuousMap.sub_apply]
  change ‖((φ-ψ) v + traceError S.μ (TraceAux.B R b) (φ-ψ) v) - (φ-ψ) v‖ ≤ _
  rw [add_sub_cancel_left]
  exact S.error_bound _ _ (TraceAux.B_cont R b) (TraceAux.B_zero R b)
    (φ-ψ).continuous τ ‖φ-ψ‖ hτ.le (norm_nonneg _) he
    (fun u => (φ-ψ).norm_coe_le_norm u) v

end Layer
end Physical
end Passive
end
