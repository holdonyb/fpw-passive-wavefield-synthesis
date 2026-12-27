import Passive.Standing

/-! The real Laplacian of a complex field at an interior minimum of its real part. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Sharp
open Cavity
open Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open Conservation Conservation.Outer Closure
variable {a b r t : ℝ} {u v : Point n → ℂ} {x y : Point n} {m : ℕ} {K U : Set (Point n)}

lemma convex_at_min {f g : ℝ → ℝ} (h : IsLocalMin f 0) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : HasDerivAt g b 0) : 0 ≤ b := by
  by_contra! hb
  have hz := h.hasDerivAt_eq_zero (hf 0)
  have hs := hg.tendsto_slope_zero_right.eventually (gt_mem_nhds hb)
  have hp : ∀ᶠ z in 𝓝[>] (0:ℝ), f 0 ≤ f z := (show ∀ᶠ z in 𝓝 0, f 0 ≤ f z from h).filter_mono
    nhdsWithin_le_nhds
  obtain ⟨z,hz',hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hp.and hs)
  obtain ⟨c,hc,he⟩ := mvt (show 0 < z from hz') (fun x _ => hf x)
  have hn := (hu ⟨hc.1,hc.2.le⟩).2
  change c⁻¹ • (g (0+c) - g 0) < 0 at hn
  rw [zero_add,hz,sub_zero,smul_eq_mul] at hn
  have hg' := neg_of_mul_neg_right hn (inv_nonneg.mpr hc.1.le)
  have hu' := (hu ⟨hz',le_rfl⟩).1
  rw [sub_zero] at he
  exact (sub_nonneg.mpr hu').not_gt (he ▸ mul_neg_of_neg_of_pos hg' hz')

lemma along (hu : Differentiable ℝ u) (x y : Point n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (u (x + s • y)).re) (D y u (x+t • y)).re t := by
  have hc : HasDerivAt (fun r : ℝ => x + r • y) y t := by
    simpa using! (((hasDerivAt_id' t).smul_const y).const_add x)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    ((hu _).hasFDerivAt.comp_hasDerivAt t hc)

lemma minimum_lap (hu : ContDiff ℝ 2 u) (h : IsLocalMin (fun z => (u z).re) x) :
    0 ≤ (laplacian u x).re := by
  rw [laplacian,Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  let d := Runge.unitAxis i
  have hl : IsLocalMin (fun s : ℝ => (u (x + s • d)).re) 0 := by
    have ht : Tendsto (fun s : ℝ => x + s • d) (𝓝 0) (𝓝 x) := by
      simpa using! ((show Continuous (fun s : ℝ => x + s • d) by fun_prop).continuousAt
        (x := 0)).tendsto
    simpa [IsLocalMin, IsMinFilter] using
      ht.eventually (show ∀ᶠ z in 𝓝 x, (u x).re ≤ (u z).re from h)
  have hd : ContDiff ℝ 1 (D d u) :=
    (hu.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).clm_apply contDiff_const
  simpa only [zero_smul,add_zero] using!
    convex_at_min hl (along (hu.differentiable (by norm_num)) x d)
      (along (hd.differentiable (by norm_num)) x d 0)
end Sharp
end Passive
end
