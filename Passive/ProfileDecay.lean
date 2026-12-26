import Passive.ProfilePhase

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}
namespace Beam
open Runge

/- Localization and decay of an oscillating integral by a vanishing translation. -/
variable {Q : Block n} {f : Point n → ℂ} {X : ℕ → Point n} {v : Point n}

def localWave (Q : Block n) (k : ℝ) (f : Point n → ℂ) (x y : Point n) :=
  Q.region.indicator f y * osc k x y

theorem osc_cont (hQ : Q.full ⊆ band n) (k : ℝ) (x : Point n) :
    ContinuousOn (osc k x) Q.full := by
  intro y hy
  have hr := ray_cont (band_pos (hQ hy))
  apply ContinuousAt.continuousWithinAt
  unfold osc planeWave dot
  fun_prop

theorem localWave_integrable (hQ : Q.full ⊆ band n) (k : ℝ) (x : Point n)
    (hf : ContinuousOn f Q.full) : Integrable (localWave Q k f x) := by
  have he : localWave Q k f x = Q.region.indicator (fun y => f y * osc k x y) := by
    funext y
    simp [localWave, Set.indicator, ite_mul]
  rw [he]
  exact (((hf.mul (osc_cont hQ k x)).integrableOn_compact Q.compact).mono_set
    Q.sub).integrable_indicator (tile_meas _ _)

def envelope (Q : Block n) (C : ℝ) : Point n → ℝ :=
  (cthickening 1 Q.full).indicator (fun _ => C)

theorem envelope_integrable (Q : Block n) (C : ℝ) : Integrable (envelope Q C) :=
  (integrableOn_const (Q.compact.cthickening.measure_lt_top.ne)).integrable_indicator
    isClosed_cthickening.measurableSet

theorem localWave_bound {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y ∈ Q.full, ‖f y‖ ≤ C)
    (k : ℝ) (x y z : Point n) (hz : ‖z‖ ≤ 1) :
    ‖localWave Q k f x (y+z)‖ ≤ envelope Q C y := by
  rw [localWave, norm_mul, osc, unit_launch, mul_one]
  by_cases h : y+z ∈ Q.region
  · have h' : y ∈ cthickening 1 Q.full :=
      mem_cthickening_of_dist_le y (y+z) 1 Q.full (Q.sub h)
        (by rw [add_comm, dist_add_self_right]; exact hz)
    rw [envelope, Set.indicator_of_mem h', Set.indicator_of_mem h]
    exact hf _ (Q.sub h)
  rw [Set.indicator_of_notMem h, norm_zero, envelope]
  exact Set.indicator_nonneg (fun _ _ => hC) _

def stepV (k : ℝ) (x v : Point n) := step k x • v

theorem stepV_lim (hk : 0 < k) (hx : Tendsto (fun j => euclidean (X j)) atTop atTop)
    (v : Point n) : Tendsto (fun j => stepV k (X j) v) atTop (𝓝 0) := by
  have ht := tendsto_nhdsWithin_iff.mp (step_lim hk hx)
  simpa [stepV] using ht.1.smul_const v

def delta (Q : Block n) (k : ℝ) (f : Point n → ℂ) (x v y : Point n) :=
  localWave Q k f x (y + stepV k x v) -
  localWave Q k (fun w => f w * gain v w) x y

theorem gain_contOn (hQ : Q.full ⊆ band n) (v : Point n) :
    ContinuousOn (gain v) Q.full :=
  fun _ hy => (gain_cont (band_pos (hQ hy))).continuousWithinAt

theorem delta_integrable (hQ : Q.full ⊆ band n) (hf : ContinuousOn f Q.full)
    (k : ℝ) (x v : Point n) : Integrable (delta Q k f x v) :=
  ((localWave_integrable hQ k x hf).comp_add_right (stepV k x v)).sub
    (localWave_integrable hQ k x (hf.mul (gain_contOn hQ v)))

theorem delta_lim (hf : ContinuousOn f Q.full) (hk : 0 < k)
    (hx : Tendsto (fun j => euclidean (X j)) atTop atTop)
    (hv : Tendsto (fun j => ray (X j)) atTop (𝓝 v))
    {y : Point n} (hy : y ∉ frontier Q.region) (hp : 0 < euclidean y) :
    Tendsto (fun j => ‖delta Q k f (X j) v y‖) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => y + stepV k (X j) v) atTop (𝓝 y) := by
    simpa using (stepV_lim hk hx v).const_add y
  have hF : ContinuousAt (Q.region.indicator f) y :=
    (hf.mono (interior_subset.trans Q.sub)).continuousAt_indicator hy
  have hlim := ((hF.tendsto.comp ht).mul (ratio_lim hk hp hx hv))
  have hz := tendsto_iff_norm_sub_tendsto_zero.mp hlim
  apply hz.congr'
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with j hj
  have he : Q.region.indicator (fun w => f w * gain v w) y =
      Q.region.indicator f y * gain v y := by
    simp [Set.indicator, ite_mul]
  rw [delta, localWave, localWave, he, stepV, osc_step k hj,
    ← mul_assoc, ← sub_mul, norm_mul, osc, unit_launch, mul_one]
  rfl

theorem delta_bound {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y ∈ Q.full, ‖f y‖ ≤ C)
    (k : ℝ) (x v y : Point n) (hz : ‖stepV k x v‖ ≤ 1) :
    ‖delta Q k f x v y‖ ≤ envelope Q C y + envelope Q C y := by
  have hg : ∀ w ∈ Q.full, ‖f w * gain v w‖ ≤ C := by
    intro w hw
    rw [norm_mul, gain, cis_unit, mul_one]
    exact hf w hw
  exact (norm_sub_le _ _).trans (add_le_add (localWave_bound hC hf k x y _ hz)
    (by simpa using localWave_bound hC hg k x y 0 (by simp)))

theorem integral_delta_lim (hvunit : dot v v = 1) (hQ : Q.full ⊆ band n) (hf : ContinuousOn f Q.full)
    (hk : 0 < k) (hx : Tendsto (fun j => euclidean (X j)) atTop atTop)
    (hv : Tendsto (fun j => ray (X j)) atTop (𝓝 v)) :
    Tendsto (fun j => ∫ y, delta Q k f (X j) v y) atTop (𝓝 0) := by
  letI : Nontrivial (Point n) := ⟨v,0,unit_ne hvunit⟩
  obtain ⟨M,hM⟩ := Q.compact.exists_bound_of_continuousOn hf
  let C := |M|
  have hC : 0 ≤ C := abs_nonneg _
  have hb (y : Point n) (hy : y ∈ Q.full) : ‖f y‖ ≤ C := (hM y hy).trans (le_abs_self _)
  have hi := envelope_integrable Q C
  have hlim : Tendsto (fun j => ∫ y, ‖delta Q k f (X j) v y‖) atTop
      (𝓝 (∫ _ : Point n, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun j y => ‖delta Q k f (X j) v y‖) (fun y => envelope Q C y + envelope Q C y)
      (Eventually.of_forall fun j => (delta_integrable hQ hf k (X j) v).norm.aestronglyMeasurable)
      ?_ (hi.add hi) ?_
    · filter_upwards [(stepV_lim hk hx v).eventually (ball_mem_nhds _ one_pos)] with j hj
      apply Eventually.of_forall
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact delta_bound hC hb k _ _ _ (by simpa [mem_ball] using hj.le)
    · filter_upwards [compl_mem_ae_iff.mpr (tile_null Q.b Q.h),
        compl_mem_ae_iff.mpr (measure_singleton (μ := volume) (0:Point n))] with y hy hne
      exact delta_lim hf hk hx hv hy (epos hne)
  rw [integral_zero] at hlim
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _) hlim)

def residual (v : Point n) (m : ℕ) (y : Point n) : ℂ :=
  (weight y : ℂ) * damp v y ^ m

theorem residual_cont (hQ : Q.full ⊆ band n) (v : Point n) (m : ℕ) :
    ContinuousOn (residual v m) Q.full := by
  have hw : ContinuousOn (fun y => (weight y : ℂ)) Q.full :=
    fun _ hy => (Complex.continuous_ofReal.continuousAt.comp
      (weight_cont (band_pos (hQ hy)))).continuousWithinAt
  exact hw.mul ((((gain_contOn hQ v).add continuousOn_const).div_const (2:ℂ)).pow m)

def loss (Q : Block n) (k : ℝ) (v : Point n) (m : ℕ) (x : Point n) :=
  ∫ y, localWave Q k (residual v m) x y

theorem loss_zero (Q : Block n) (k : ℝ) (v x : Point n) :
    loss Q k v 0 x = ∫ y in Q.region, wave k y x := by
  rw [loss, ← integral_indicator (show MeasurableSet Q.region from tile_meas _ _)]
  apply integral_congr_ae
  filter_upwards with y
  simp [localWave, residual, Set.indicator, ite_mul, wave, osc, Block.region]

theorem loss_succ (hQ : Q.full ⊆ band n) (k : ℝ) (v x : Point n) (m : ℕ) :
    loss Q k v m x - loss Q k v (m+1) x = (∫ y, delta Q k (residual v m) x v y) / 2 := by
  have hc := residual_cont hQ v m
  have hi := localWave_integrable hQ k x hc
  have hi' : Integrable (localWave Q k (fun w => residual v m w * gain v w) x) := localWave_integrable hQ k x (hc.mul (gain_contOn hQ v))
  rw [loss, loss, ← integral_sub hi (localWave_integrable hQ k x (residual_cont hQ v (m+1)))]
  unfold delta
  rw [integral_sub (hi.comp_add_right _) hi', integral_add_right_eq_self, ← integral_sub hi hi',
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ Q.region
  · simp only [localWave, Set.indicator_of_mem hy, residual, pow_succ, damp]
    ring
  simp [localWave, hy]

theorem loss_approx (hvunit : dot v v = 1) (hQ : Q.full ⊆ band n)
    (hk : 0 < k) (hx : Tendsto (fun j => euclidean (X j)) atTop atTop)
    (hv : Tendsto (fun j => ray (X j)) atTop (𝓝 v)) (m : ℕ) :
    Tendsto (fun j => loss Q k v 0 (X j) - loss Q k v m (X j)) atTop (𝓝 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hd := (integral_delta_lim hvunit hQ (residual_cont hQ v m) hk hx hv).div_const (2:ℂ)
    rw [zero_div] at hd
    have h := ih.add hd
    rw [zero_add] at h
    apply h.congr'
    filter_upwards with j
    rw [← loss_succ hQ]
    ring

theorem loss_bound (Q : Block n) (k : ℝ) (v x : Point n) (m : ℕ) :
    ‖loss Q k v m x‖ ≤ ∫ y in Q.region, ‖residual v m y‖ := by
  apply (norm_integral_le_integral_norm _).trans
  apply le_of_eq
  rw [← integral_indicator (show MeasurableSet Q.region from tile_meas _ _)]
  apply integral_congr_ae
  filter_upwards with y
  rw [localWave, norm_mul, osc, unit_launch, mul_one]
  by_cases hy : y ∈ Q.region <;> simp [hy]

theorem residual_small (hn : 2 ≤ n) (hv : dot v v = 1) (hQ : Q.full ⊆ band n) :
    Tendsto (fun m => ∫ y in Q.region, ‖residual v m y‖) atTop (𝓝 0) := by
  have hi (m : ℕ) : IntegrableOn (residual v m) Q.region :=
    ((residual_cont hQ v m).integrableOn_compact Q.compact).mono_set Q.sub
  have h : Tendsto (fun m => ∫ y in Q.region, ‖residual v m y‖) atTop
      (𝓝 (∫ _ in Q.region, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (F := fun m y => ‖residual v m y‖) (fun y => ‖residual v 0 y‖)
      (fun m => (hi m).norm.aestronglyMeasurable) (hi 0).norm ?_ ?_
    · intro m
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), residual, residual,
        pow_zero, mul_one, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (damp_le _ _))
    · filter_upwards [ae_restrict_mem (show MeasurableSet Q.region from tile_meas _ _),
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (line_null hn hv))] with y hy hne
      have hd := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (damp_lt hv (hQ (Q.sub hy)) hne)
      simpa [residual] using (hd.const_mul (weight y : ℂ)).norm
  simpa using h

theorem decay_sequence (hn : 2 ≤ n) (hvunit : dot v v = 1) (hQ : Q.full ⊆ band n)
    (hk : 0 < k) (hx : Tendsto (fun j => euclidean (X j)) atTop atTop)
    (hv : Tendsto (fun j => ray (X j)) atTop (𝓝 v)) :
    Tendsto (fun j => Q.H k (X j)) atTop (𝓝 0) := by
  have h : Tendsto (fun j => loss Q k v 0 (X j)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    obtain ⟨m,hm⟩ := ((residual_small hn hvunit hQ).eventually
      (gt_mem_nhds (half_pos hε))).exists
    filter_upwards [Metric.tendsto_nhds.mp (loss_approx hvunit hQ hk hx hv m)
      (ε/2) (half_pos hε)] with j hj
    rw [dist_zero_right] at hj ⊢
    exact (norm_le_norm_sub_add _ _).trans_lt
      ((add_lt_add hj ((loss_bound Q k v (X j) m).trans_lt hm)).trans_eq (add_halves ε))
  simpa only [loss_zero, Block.H, Block.avg, zero_div] using h.div_const ((Q.h : ℂ)^n)

theorem direction_compact (n : ℕ) : IsCompact {v : Point n | dot v v = 1} := by
  refine (band_compact n).of_isClosed_subset
    (isClosed_eq (by unfold dot; fun_prop) continuous_const) ?_
  intro v hv
  change dot v v = 1 at hv
  simp [band, eunit hv]
  norm_num

/-- Uniform decay over all directions, including sequences approaching the cap. -/
theorem decay (hn : 2 ≤ n) (hk : 0 < k) (hQ : Q.full ⊆ band n)
    (η : ℝ) (hη : 0 < η) : ∃ B : ℝ, ∀ x, B ≤ euclidean x → ‖Q.H k x‖ < η := by
  by_contra! h
  choose U hu hbad using fun j : ℕ => h ((j:ℝ)+1)
  have hunit (j : ℕ) : dot (ray (U j)) (ray (U j)) = 1 :=
    ray_unit ((by positivity : 0 < (j:ℝ)+1).trans_le (hu j))
  have hx : Tendsto (fun j => euclidean (U j)) atTop atTop :=
    tendsto_atTop_mono (fun j => (le_of_lt (lt_add_one (j:ℝ))).trans (hu j))
      tendsto_natCast_atTop_atTop
  obtain ⟨v,hv,φ,hφ,hlim⟩ := (direction_compact n).tendsto_subseq
    (x := fun j => ray (U j)) hunit
  have ht := decay_sequence (X := U ∘ φ) hn hv hQ hk (hx.comp hφ.tendsto_atTop) hlim
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp ht η hη).exists
  rw [dist_zero_right] at hj
  exact (hbad (φ j)).not_gt hj

end Beam
end Physical
end Passive
end
