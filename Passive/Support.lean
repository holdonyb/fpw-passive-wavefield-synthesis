import Passive.Kernel

/-! Analytic continuation off the compact set and a uniform heat estimate. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
namespace Passive
namespace Runge
variable {n : ℕ} {K : Set (Point n)} [CompactSpace K] {k : ℝ}
open Complex (I)

variable {L : Functional K} {j : Fin n}

def sep (x : Point n) (Y : Freq n) : ℝ :=
  (∑ i, ((x i : ℂ) - Y i)^2).re

theorem continuous_sep : Continuous (fun p : Point n × Freq n => sep p.1 p.2) := by
  unfold sep
  fun_prop

theorem sep_real (x y : Point n) : sep x (embed y) = dot (x-y) (x-y) := by
  unfold sep
  have h : (∑ i, ((x i : ℂ) - embed y i)^2) = (dot (x-y) (x-y) : ℂ) := by
    simp [dot, embed, sq]
  rw [h, Complex.ofReal_re]

theorem sep_pos {x y : Point n} (h : x ≠ y) : 0 < sep x (embed y) := by
  rw [sep_real]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact (sq_pos_of_ne_zero (show (x-y) i ≠ 0 from sub_ne_zero.mpr hi)).trans_le
    (coord_le_dot _ i)

omit [CompactSpace K] in
theorem uniform_sep {E : Set (Point n)} (hK : IsCompact K) (hE : IsCompact E)
    (hdis : Disjoint K E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ E, ∀ x ∈ K, δ < sep x (embed y) := by
  let g (p : Point n × Point n) := sep p.1 (embed p.2)
  have hg : Continuous g := by unfold g sep embed; fun_prop
  by_cases h : (K ×ˢ E).Nonempty
  · obtain ⟨p,hp,hm⟩ := (hK.prod hE).exists_isMinOn h hg.continuousOn
    have hpos : 0 < g p := sep_pos (fun he => Set.disjoint_left.mp hdis hp.1 (show p.1 ∈ E from he.symm ▸ (show p.2 ∈ E from hp.2)))
    refine ⟨g p/2, half_pos hpos, ?_⟩
    intro y hy x hx
    have hs : (x,y) ∈ K ×ˢ E := ⟨hx,hy⟩
    have hu : g p ≤ g (x,y) := hm.le hs
    exact (half_lt_self hpos).trans_le hu
  · exact ⟨1,one_pos, fun y hy x hx => (h ⟨(x,y),hx,hy⟩).elim⟩

theorem compact_strict {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} (hs : IsCompact s) {f : X × Y → ℝ} (hf : Continuous f)
    {y : Y} {δ : ℝ} (h : ∀ x ∈ s, δ < f (x,y)) :
    ∀ᶠ z in 𝓝 y, ∀ x ∈ s, δ < f (x,z) := by
  have hop : IsOpen {p : X × Y | δ < f p} := isOpen_lt continuous_const hf
  have hsub : s ×ˢ {y} ⊆ {p : X × Y | δ < f p} := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    change z = y at hz
    subst z
    exact h x hx
  obtain ⟨u,v,_,hv,hSu,hyv,huv⟩ := generalized_tube_lemma hs isCompact_singleton hop hsub
  filter_upwards [hv.mem_nhds (hyv (Set.mem_singleton y))] with z hz
  intro x hx
  have hm : (x,z) ∈ u ×ˢ v := ⟨hSu hx,hz⟩
  exact huv hm

omit [CompactSpace K] in
theorem sep_tube {y : Point n} (hK : IsCompact K) (hy : y ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ Y in 𝓝 (embed y), ∀ x ∈ K, δ < sep x Y := by
  obtain ⟨δ,hδ,h⟩ := uniform_sep hK (isCompact_singleton (x := y))
    (Set.disjoint_singleton_right.mpr hy)
  refine ⟨δ,hδ,?_⟩
  exact compact_strict hK (continuous_sep (n := n)) (y := embed y) (δ := δ)
    (h y (Set.mem_singleton y))

theorem mass_bounded (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → mass n t * Real.exp (-c/t) ≤ C := by
  have he := (mass_decay n hc).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨max 1 (mass n r), le_max_of_le_left zero_le_one, fun t ht => ?_⟩
  by_cases h : t < r
  · apply le_max_of_le_left
    exact le_of_lt (hb (show t ∈ ball 0 r ∩ Ioi 0 from
      ⟨by simpa [Real.dist_eq, abs_of_pos ht] using h,ht⟩))
  apply le_max_of_le_right
  exact (mul_le_of_le_one_right (mass_pos n ht).le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht.le))).trans
      (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left
        Real.pi_pos.le hr (le_of_not_gt h)) (by positivity))


theorem source_bound (L : Functional K) (k : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ Y, (∀ x ∈ K, δ < sep x Y) →
      ‖L (kernel K k t Y)‖ ≤ M := by
  obtain ⟨C,hC,h⟩ := mass_bounded n (show 0 < δ/4 by positivity)
  refine ⟨‖L‖ * (Real.exp (k^2) * C),by positivity, ?_⟩
  intro t ht Y hsep
  have ht0 := ht.1
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((ContinuousMap.norm_le _ (by positivity)).mpr ?_) (norm_nonneg _))
  intro x
  rw [kernel_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mass_pos _ ht0),
    Complex.norm_exp, Complex.sub_re, ← Complex.ofReal_ofNat 4, ← Complex.ofReal_mul,
    Complex.div_ofReal_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  change mass n t * Real.exp (t*k^2 - sep x.val Y / (4*t)) ≤ _
  have h₁ : t*k^2 ≤ k^2 := mul_le_of_le_one_left (sq_nonneg _) ht.2
  have h₂ := div_le_div_of_nonneg_right (hsep x.val x.property).le
    (show 0 ≤ 4*t by positivity)
  calc
    _ ≤ mass n t * Real.exp (k^2 + -(δ/4)/t) := by
      apply mul_le_mul_of_nonneg_left _ (mass_pos _ ht0).le
      rw [Real.exp_le_exp, neg_div, div_div]
      linarith
    _ = Real.exp (k^2) * (mass n t * Real.exp (-(δ/4)/t)) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h _ ht0) (Real.exp_pos _).le

def Division.potential (D : Division L k j) (Y : Freq n) :=
  D.heat 1 Y - ∫ t in Ioc (0:ℝ) 1, L (kernel K k t Y)

theorem Division.potential_analytic (D : Division L k j) {y v : Point n} {s : ℝ}
    (hy : y + s • v ∉ K) :
    AnalyticAt ℝ (fun a : ℝ => D.potential (embed (y + a • v))) s := by
  obtain ⟨δ,hδ,h⟩ := sep_tube (isCompact_iff_compactSpace.mpr inferInstance) hy
  rw [← line_real] at h
  obtain ⟨M,_,hM⟩ := source_bound L k hδ
  have hl : Continuous (line y v) := by unfold line; fun_prop
  let U := {z : ℂ | ∀ x ∈ K, δ < sep x (line y v z)}
  have hu : U ∈ 𝓝 (s : ℂ) := hl.continuousAt h
  have hd : DifferentiableOn ℂ (fun z => D.potential (line y v z)) (interior U) := by
    intro z hz
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    apply DifferentiableAt.differentiableWithinAt
    refine (D.heat_line y v z).sub ?_
    apply diff_integral (F := fun w t => L (kernel K k t (line y v w)))
      (fun w => kernel_meas L k _) (fun t => kernel_line L k t y v) hr (integrable_const M)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact fun w hw => hM t ht _ (hr' hw)
  have hA : AnalyticAt ℝ (fun z => D.potential (line y v z)) (s : ℂ) :=
    (hd.analyticAt (interior_mem_nhds.mpr hu)).restrictScalars
  have hr : AnalyticAt ℝ (fun r : ℝ => (r : ℂ)) s := Complex.ofRealCLM.analyticAt s
  simpa only [Function.comp_def, line_real] using hA.comp hr


/-- Uniform convergence of the heat regularization on every compact set
disjoint from the support of the original functional. -/
theorem Division.off_bound (D : Division L k j) {E : Set (Point n)} (hE : IsCompact E)
    (hdis : Disjoint K E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ E, ∀ t ∈ Ioc (0:ℝ) 1,
      ‖D.heat t (embed y) - D.potential (embed y)‖ ≤ M*t := by
  obtain ⟨δ,hδ,hsep⟩ := uniform_sep (isCompact_iff_compactSpace.mpr inferInstance) hE hdis
  obtain ⟨M,hM,hb⟩ := source_bound L k hδ
  refine ⟨M,hM,?_⟩
  intro y hy t ht
  let f (s : ℝ) := L (kernel K k s (embed y))
  have hf (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) : ‖f s‖ ≤ M := hb s hs _ (hsep _ hy)
  have hi : IntegrableOn f (Ioc 0 1) := by
    apply (integrable_const M).mono' (kernel_meas L k _).aestronglyMeasurable
    exact (ae_restrict_mem measurableSet_Ioc).mono hf
  have hst : Disjoint (Ioc 0 t) (Ioc t 1) :=
    Set.disjoint_left.mpr (fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂.1)
  have hadd := setIntegral_union hst measurableSet_Ioc
    (hi.mono_set (Ioc_subset_Ioc_right ht.2))
    (hi.mono_set (Ioc_subset_Ioc_left ht.1.le))
  rw [Ioc_union_Ioc_eq_Ioc ht.1.le ht.2] at hadd
  have hdiff := D.heat_diff y ht.1 ht.2
  have he : D.heat t (embed y) - D.potential (embed y) = ∫ s in Ioc 0 t, f s := by
    change D.heat t (embed y) - (D.heat 1 (embed y) - ∫ s in Ioc 0 1, f s) = _
    change _ = ∫ s in Ioc t 1, f s at hdiff
    rw [hadd, ← hdiff]
    ring
  rw [he]
  have h := norm_setIntegral_le_of_norm_le_const (f := f) (μ := volume)
    (s := Ioc 0 t) (by simp) (fun s hs => hf _ (Ioc_subset_Ioc_right ht.2 hs))
  simpa [Real.volume_real_Ioc, max_eq_left ht.1.le] using h

theorem Division.far_zero (D : Division L k j) {R : ℝ}
    (hKR : ∀ x : K, |x.val j| ≤ R) {y : Point n} (hy : R+1 < y j) :
    D.potential (embed y) = 0 := by
  have hdis : Disjoint K {y} := by
    rw [Set.disjoint_singleton_right]
    intro h
    have hle : y j ≤ R := (le_abs_self _).trans (hKR ⟨y,h⟩)
    linarith
  obtain ⟨M,_,hm⟩ := D.off_bound isCompact_singleton hdis
  apply tendsto_nhds_unique _ (D.far_limit hKR hy)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun t : ℝ => M*t) (𝓝[>] 0) (𝓝 0) from by
      simpa using ((show Continuous (fun t : ℝ => M*t) by fun_prop).continuousWithinAt
        (s := Ioi (0 : ℝ)) (x := 0)).tendsto)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  exact hm y (Set.mem_singleton y) t ht


/-- A compact observation set may have holes as long as no source of the
cutoff field lies in a bounded component of the complement. -/
def Visible (K E : Set (Point n)) (j : Fin n) : Prop :=
  ∀ y ∈ E, ∀ R : ℝ, ∃ S : Set (Point n), IsPreconnected S ∧ S ⊆ Kᶜ ∧ y ∈ S ∧
    ∃ z ∈ S, R < z j

omit [CompactSpace K] in
theorem Visible.disjoint {E : Set (Point n)} (h : Visible K E j) : Disjoint K E := by
  rw [Set.disjoint_left]
  intro y hy he
  obtain ⟨_,_,hs,hy',_⟩ := h y he 0
  exact hs hy' hy

omit [CompactSpace K] in
theorem connected_visible (hK : IsCompact K) (h : IsPreconnected Kᶜ)
    {E : Set (Point n)} (he : Disjoint K E) (j : Fin n) : Visible K E j := by
  intro y hy R
  letI := isCompact_iff_compactSpace.mp hK
  obtain ⟨B,_,hb⟩ := bound_char_coordinate j K
  let z : Point n := fun _ => max B R + 1
  refine ⟨Kᶜ,h,Subset.rfl,fun ha => Set.disjoint_left.mp he ha hy,
    z,?_,(le_max_right B R).trans_lt (lt_add_one _)⟩
  intro hz
  have hm : max B R + 1 ≤ B := (le_abs_self _).trans (hb ⟨z,hz⟩)
  linarith [le_max_left B R]

theorem Division.zero_visible (D : Division L k j) {E : Set (Point n)}
    (h : Visible K E j) (y : Point n) (hy : y ∈ E) :
    D.potential (embed y) = 0 := by
  obtain ⟨R,_,hb⟩ := bound_char_coordinate j K
  obtain ⟨S,hS,hsub,hys,z,hz,hr⟩ := h y hy (R+1)
  let Z := {x : Point n | D.potential (embed x) = 0}
  have hz' : z ∈ interior Z := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [(isOpen_lt continuous_const (continuous_apply j)).mem_nhds hr] with w hw
    exact D.far_zero hb hw
  have hcl : closure (interior Z) ∩ S ⊆ interior Z := by
    rintro x ⟨hx,hxS⟩
    have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
    obtain ⟨r,hr,hrK⟩ := Metric.mem_nhds_iff.mp
      (hK.isClosed.isOpen_compl.mem_nhds (hsub hxS))
    obtain ⟨p,hp,hp'⟩ := mem_closure_iff_nhds.mp hx _ (ball_mem_nhds x hr)
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset (ball_mem_nhds x hr) ?_
    intro q hq
    let f (s : ℝ) := D.potential (embed (p + s • (q-p)))
    have hf : AnalyticOnNhd ℝ f (Icc 0 1) := by
      intro s hs
      exact D.potential_analytic (hrK ((convex_ball x r).add_smul_sub_mem hp hq hs))
    have he : f =ᶠ[𝓝 0] 0 := by
      have hc : Continuous (fun s : ℝ => p + s • (q-p)) := by fun_prop
      have ha : Tendsto (fun s : ℝ => p + s • (q-p)) (𝓝 0) (𝓝 p) := by
        simpa using hc.tendsto 0
      exact ha (mem_interior_iff_mem_nhds.mp hp')
    have e := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc
      (left_mem_Icc.mpr zero_le_one) he (right_mem_Icc.mpr zero_le_one)
    simpa [f, Z] using e
  change y ∈ Z
  exact interior_subset (hS.subset_of_closure_inter_subset isOpen_interior ⟨z,hz,hz'⟩ hcl hys)

end Runge
end Passive
end
