import Passive.OuterFunctional

/-! The physical ball has connected complement. First-order Runge approximation
therefore transfers annihilation of all plane waves to every exterior pole. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open Closure
open scoped ComplexConjugate
variable {a b ε δ : ℝ} {x d : Point n} {u v w : Point n → ℂ}

namespace Outer

/-- A radial change sends the exterior of the product-norm ball onto the exterior
of the physical ball, so Runge applies at the exact Euclidean boundary. -/
lemma region_exterior_connected (hn : 2 ≤ n) (hb : 0 < b) :
    IsConnected (region n b)ᶜ := by
  let F (x : Point n) := ‖x‖ • ray x
  have hp (x : Point n) (h : x ∈ (closedBall (0 : Point n) b)ᶜ) : b < ‖x‖ :=
    not_le.mp (fun hh => h (mem_closedBall_zero_iff.mpr hh))
  have hc : ContinuousOn F (closedBall (0 : Point n) b)ᶜ := by
    intro x hx
    have h := (hb.trans (hp x hx)).trans_le (norm_le_e x)
    exact (continuousAt_id.norm.smul (Beam.ray_cont h)).continuousWithinAt
  have he : F '' (closedBall (0 : Point n) b)ᶜ = (region n b)ᶜ := by
    ext y
    change (_ ↔ ¬euclidean y ≤ b)
    constructor
    · rintro ⟨x,hx,rfl⟩
      have h := hp x hx
      unfold F
      rw [Beam.escale (norm_nonneg _), rayLen ((hb.trans h).trans_le (norm_le_e x)), mul_one]
      exact h.not_ge
    intro hy
    have h := not_le.mp hy
    have hr := hb.trans h
    have hne : y ≠ 0 := by rintro rfl; rw [ezero] at hr; exact lt_irrefl _ hr
    have hn' := norm_pos_iff.mpr hne
    let t := euclidean y / ‖y‖
    have ht : 0 < t := div_pos hr hn'
    have hs : ‖t • y‖ = euclidean y := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact div_mul_cancel₀ _ hn'.ne'
    refine ⟨t • y, ?_, ?_⟩
    · rw [mem_compl_iff, mem_closedBall_zero_iff, hs]
      exact hy
    · unfold F
      rw [hs, Beam.ray_scale ht, rayMul hr]
  rw [← he]
  exact (Interior.outside_connected hn hb).image F hc

lemma pole_regular_on (R : Radial n k) {y : Point n} (h : euclidean x < euclidean y) :
    Regular k (pole R y) x :=
  pole_regular R (epos (sub_ne_zero.mpr (fun he => h.ne (congrArg euclidean he))))

lemma pole_packet (R : Radial n k) (hn : 2 ≤ n) (hk : 0 < k)
    (hb : 0 < b) {y : Point n} (hy : b < euclidean y) (hδ : 0 < δ) :
    ∃ A : WavePacket n,
      CmError (region n b) (⟨Runge.packet A k⟩ : JetField n 1) ⟨pole R y⟩ δ := by
  let U := {x : Point n | euclidean x < euclidean y}
  have hsub : region n b ⊆ U := fun _ hx => lt_of_le_of_lt hx hy
  have h2 : ContDiffOn ℝ 2 (pole R y) U := fun _ h =>
    (twice (pole_regular_on R h)).contDiffWithinAt
  let T : HelmholtzTarget n 1 k := ⟨region n b, U, pole R y,
    ⟨0, by change euclidean (0 : Point n) ≤ b; rw [ezero]; exact hb.le⟩,
    regcompact n b, hsub, isOpen_lt econt continuous_const, h2, h2.of_le (by norm_num),
    region_exterior_connected hn hb, fun _ h => (pole_regular_on R h).pde⟩
  obtain ⟨A,hA⟩ := Runge.approximation hn hk (Interior.axis hn) T hδ
  refine ⟨Runge.prependIncident A (Interior.axis hn), hδ, ?_⟩
  intro i x hx
  have he := hA.2 i x hx
  unfold JetField.jet at he
  rw [Runge.output_eq] at he
  exact he

/-- Vanishing on the plane waves implies vanishing on every outside pole. -/
lemma plane_to_pole (R : Radial n k) (hn : 2 ≤ n) (hk : 0 < k)
    (ha : 0 < a) (hab : a < b) (hu : ShellSmooth a b u)
    (hplane : ∀ d : Point n, dot d d = 1 → L a b u (planeWave k d) = 0)
    {y : Point n} (hy : b < euclidean y) : L a b u (pole R y) = 0 := by
  by_contra hne
  obtain ⟨δ,hδ,hL⟩ := L_uniform ha hab hu (norm_pos_iff.mpr hne)
  obtain ⟨A,hA⟩ := pole_packet R hn hk (ha.trans hab) hy hδ
  have hv : ShellSmooth a b (Runge.packet A k) := fun _ _ => (Runge.packet_contDiff _ _ 2).contDiffAt
  have hw : ShellSmooth a b (pole R y) := fun _ hx => twice (pole_regular_on R (hx.2.trans_lt hy))
  have he := hL _ _ hv hw ⟨hδ, fun i z hz => hA.2 i z hz.2⟩
  rw [L_packet_zero ha hab hu hplane A, zero_sub, norm_neg] at he
  exact lt_irrefl _ he

end Outer
end Conservation
end Passive
end
