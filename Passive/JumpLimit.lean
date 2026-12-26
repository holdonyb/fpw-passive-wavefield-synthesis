import Passive.MirrorSlope

/-! Poisson recovery of a continuous density. An annihilator of all traces vanishes. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open TraceAux
variable (R : Radial n k) (b : Ball n) (f : Density n)

lemma amp_diff (v : Sph n) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in spatial v, ∀ u : Sph n,
      ‖A R b (euclidean (reflect x-u.val)) - A R b (euclidean (x-u.val))‖ < η := by
  have hc := (isCompact_Icc (a := 0) (b := (3:ℝ))).uniformContinuousOn_of_continuous
    ((A_cont R b).mono Icc_subset_Ici_self)
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hc η hη
  filter_upwards [spatial_close v, (spatial_scale v).eventually
    (lt_mem_nhds (show 1-δ/3 < 1 by linarith))] with x hx hh
  obtain ⟨ho,_,h3⟩ := hx
  intro u
  have he := (Spherical.dist_pos ho u).le
  have hs := scale_lt ho
  have hl := mul_le_of_le_one_left he hs.le
  rw [reflect_dist ho,←dist_eq_norm]
  apply hd _ ⟨mul_nonneg (scale_pos ho).le he,hl.trans (h3 u)⟩ _ ⟨he,h3 u⟩
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith [mul_le_mul_of_nonneg_left (h3 u) (sub_nonneg.mpr hs.le)]

lemma jump_limit (hn : 2 ≤ n) (v : Sph n) :
    Tendsto (jump b (single R (data hn) b f)) (spatial v) (𝓝 (2*f v)) := by
  let P := fun x => 2 * ∫ u, Spherical.layer poisson (Spherical.amp (A R b) f) x u
    ∂Spherical.uniform n
  have hp : Tendsto P (spatial v) (𝓝 (2*f v)) := by
    simpa only [A_zero,one_mul] using
      (Spherical.poisson_lim hn (A_cont R b) f.continuous v).const_mul (2 : ℂ)
  have ht : Tendsto (fun x => jump b (single R (data hn) b f) x - P x)
      (spatial v) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := ε / (2*(‖f‖+1))
    have hη : 0 < η := by unfold η; positivity
    filter_upwards [outside_event v, amp_diff R b v hη] with x ho hd
    rw [dist_zero_right]
    unfold P
    rw [jump_error_eq R b f hn ho]
    have h₁ := Spherical.poisson_bound hn ho.le
    have h₂ := Spherical.weak_bound hn ho.le
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le
      (((h₁.integrable.add h₂.integrable).mul_const η).mul_const ‖f‖) ?_) ?_
    · filter_upwards with u
      simp only [norm_mul,Complex.norm_real,Pi.add_apply]
      have h := norm_sub_le (poisson x u) (Spherical.weak x u)
      rw [Real.norm_of_nonneg (h₁.nonneg u),Real.norm_of_nonneg (h₂.nonneg u)] at h
      exact mul_le_mul (mul_le_mul h (hd u).le (norm_nonneg _)
        (add_nonneg (h₁.nonneg u) (h₂.nonneg u))) (f.norm_coe_le_norm u) (by positivity)
          (by have := h₁.nonneg u; have := h₂.nonneg u; positivity)
    simp only [integral_mul_const,Pi.add_apply]
    rw [integral_add h₁.integrable h₂.integrable]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add h₁.bound h₂.bound) hη.le) (norm_nonneg _))
    unfold η
    field_simp
    linarith
  simpa only [sub_add_cancel,zero_add] using ht.add hp

lemma smooth_jump {u : Point n → ℂ} (v : Sph n) (h : ContDiffAt ℝ ∞ u (rim b v.val)) :
    Tendsto (jump b u) (spatial v) (𝓝 0) := by
  have hd : ContinuousAt (slope b u) v.val := by
    have hc := (h.continuousAt_fderiv (by simp)).comp (rim_cont b).continuousAt
    exact continuousAt_const.mul (hc.clm_apply (continuousAt_const.smul continuousAt_id))
  have hh : Tendsto (fun x => (scale x : ℂ)^(n-2)) (spatial v) (𝓝 1) := by
    simpa using ((spatial_scale v).ofReal.pow (n-2))
  unfold jump
  simpa only [one_mul,sub_self,Function.comp_def,id_eq] using
    (hh.mul (hd.tendsto.comp (spatial_reflect v))).sub (hd.tendsto.comp (spatial_id v))

variable (A : Rig n)

lemma spatial_zone (i : A.J) (v : Sph n) :
    ∀ᶠ x in spatial v, rim (A.b i) x ∈ A.zone := by
  refine eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · subst j
    exact (outside_event v).mono fun x hx => rim_outside _ hx
  have ho : IsOpen (outside (A.b j)) :=
    isOpen_lt continuous_const (econt.comp (continuous_id.sub continuous_const))
  exact (rim_lim (A.b i) v).eventually (ho.eventually_mem (A.outsideRim hij v))

lemma slope_of_sum_zero {x : Point n} {u w : Point n → ℂ}
    (h : ∀ᶠ y in 𝓝 (rim b x), u y + w y = 0) : slope b u x = slope b (-w) x := by
  have he : u =ᶠ[𝓝 (rim b x)] -w := h.mono fun _ hy => eq_neg_of_add_eq_zero_left hy
  rw [slope,slope,D,D,he.fderiv_eq]

include R in
lemma density_zero (hn : 2 ≤ n) (hk : 0 < k)
    (g : A.Input) (h : ∀ q ∈ traces A k, listPair (dual (data hn)) q g = 0)
    (i : A.J) (v : Sph n) : g i v = 0 := by
  letI := spatial_ne v
  let W := rest R (data hn) A g i
  let u := single R (data hn) (A.b i) (g i)
  have ht : Tendsto (jump (A.b i) u) (spatial v) (𝓝 0) := by
    apply (smooth_jump (A.b i) (u := -W) v (rest_reg R (data hn) A g i v).smooth.neg).congr'
    filter_upwards [outside_event v,spatial_zone A i v] with x hx hz
    have hw (y : Point n) : u y + W y = field R (data hn) A g y := (rest_eq _ _ _ _ i y).symm
    have hi := reflect_inside (A.b i) hx
    symm
    unfold jump
    congr 1
    · congr 1
      apply slope_of_sum_zero
      filter_upwards [(inner_open _).mem_nhds hi] with y hy
      rw [hw,interior_zero R _ _ h (i := i) hy]
    apply slope_of_sum_zero
    filter_upwards [A.zoneOpen.mem_nhds hz] with y hy
    rw [hw,field_zero R A g hn hk h y hy]
  exact (mul_eq_zero.mp (tendsto_nhds_unique (jump_limit R (A.b i) (g i) hn v) ht)).resolve_left
    two_ne_zero
end Boundary
end Passive
end
