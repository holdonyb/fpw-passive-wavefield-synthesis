import Passive.RadialScale

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}

namespace RadialKernel

variable {a r t x y : ℝ} {m : ℕ}

lemma sublinear_limit {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hd : Tendsto (deriv f) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => f t / t) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hb : ∀ᶠ t : ℝ in atTop, 0 < t ∧ ‖deriv f t‖ < ε / 2 := by
    filter_upwards [eventually_gt_atTop 0,
      Metric.tendsto_nhds.mp hd (ε/2) (by positivity)] with t ht h
    exact ⟨ht, by simpa using h⟩
  obtain ⟨t₀, h₀⟩ := eventually_atTop.1 hb
  have hpos := (h₀ t₀ le_rfl).1
  filter_upwards [eventually_ge_atTop t₀, eventually_gt_atTop (‖f t₀‖ / (ε/2))] with t ht ht'
  have htpos := hpos.trans_le ht
  have he : ‖f t₀‖ < t * (ε / 2) := (div_lt_iff₀ (by positivity : 0 < ε/2)).1 ht'
  have hle : ‖f t - f t₀‖ ≤ ε/2 * ‖t - t₀‖ := by
    apply Convex.norm_image_sub_le_of_norm_deriv_le (s := Ici t₀) (fun x _ => hf x)
      (fun x hx => (h₀ x hx).2.le) (convex_Ici t₀) (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr ht)] at hle
  rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg htpos.le,
    div_lt_iff₀ htpos]
  nlinarith [norm_le_norm_sub_add (f t) (f t₀)]

/-- A derivative asymptotic fixes the leading logarithmic singularity. -/
lemma near_log_of_near_deriv {f : ℝ → ℂ}
    (hf : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hd : Tendsto (fun r : ℝ => (r:ℂ) * deriv f r) (𝓝[>] 0) (𝓝 (-1))) :
    Tendsto (fun r : ℝ => f r / (-(Real.log r : ℂ))) (𝓝[>] 0) (𝓝 1) := by
  let g (t : ℝ) : ℂ := f (Real.exp (-t)) - t
  have hder (t : ℝ) : HasDerivAt g
      (-((Real.exp (-t):ℂ) * deriv f (Real.exp (-t))) - 1) t := by
    have h₁ : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-(Real.exp (-t))) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    have h₂ := (hf _ (Real.exp_pos (-t))).hasDerivAt.scomp t h₁
    simpa only [g, Pi.sub_def, Function.comp_def, Complex.real_smul, Complex.ofReal_neg, neg_mul,
      Complex.ofReal_one] using h₂.sub (hasDerivAt_id' t).ofReal_comp
  have hlim : Tendsto (deriv g) atTop (𝓝 0) := by
    have he : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝[>] 0) := by
      exact tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero,
        Eventually.of_forall fun _ => Real.exp_pos _⟩
    have h := (hd.comp he).neg.sub_const 1
    rw [neg_neg, sub_self] at h
    exact h.congr' (Eventually.of_forall fun t => (hder t).deriv.symm)
  have h := sublinear_limit (show Differentiable ℝ g from fun t => (hder t).differentiableAt) hlim
  have hl := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hh := (h.comp hl).add_const 1
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with r hr
  have hr' : (Real.log r : ℂ) ≠ 0 := by exact_mod_cast (Real.log_neg hr.1 hr.2).ne
  simp only [Function.comp_apply, g, neg_neg, Real.exp_log hr.1, Complex.ofReal_neg]
  field_simp
  ring

end RadialKernel
end Physical
end Passive
end
