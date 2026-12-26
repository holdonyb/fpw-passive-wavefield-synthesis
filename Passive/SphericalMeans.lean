import Passive.Closure

/-! All packet means have the same complex phase up to a real factor. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Closure
open Physical Physical.Layer
variable {n m : ℕ} {k : ℝ} {d : Point n} {K : Set (Point n)}

open Spherical
variable {a : Point n} {r s ε : ℝ}

lemma reflection_value (ha : dot a a = 1) (hd : dot d d = 1) (u : Sph n) :
    dot a (reflect (a+d) u).val = dot d u.val := by
  let v := a+d
  have h : (reflect v u).val = (2 * (dot v u.val / dot v v)) • v - u.val := by
    funext i
    simpa using reflect_coord v u i
  change dot a (reflect v u).val = _
  rw [h,dotDiff,dotScale]
  have hv : dot v v = 2 * dot a v := by
    unfold v
    rw [dotPlus,dotSum,dotSum,ha,hd,Runge.dot_comm d a]
    ring
  have hu : dot v u.val = dot a u.val + dot d u.val := dotPlus _ _ _
  by_cases h0 : dot v v = 0
  · have he : v = 0 := by
      by_contra hn
      exact (pow_pos (epos hn) 2).ne' (by rw [euclidean_sq,h0])
    have ht : dot v u.val = 0 := by simp [he,dot]
    rw [ht,zero_div,mul_zero,zero_mul]
    linear_combination hu - ht
  rw [show 2 * (dot v u.val / dot v v) * dot a v =
    (dot v u.val / dot v v) * (2 * dot a v) by ring,← hv,div_mul_cancel₀ _ h0,hu]
  ring

def average (k : ℝ) (d : Point n) (r : ℝ) : ℂ :=
  ∫ u : Sph n, planeWave k d (r • u.val) ∂uniform n

lemma wave_cont (k : ℝ) (d : Point n) (r : ℝ) :
    Continuous (fun u : Sph n => planeWave k d (r • u.val)) :=
  (planeWave_contDiff k d).continuous.comp (continuous_const.smul continuous_subtype_val)

lemma average_eq (ha : dot a a = 1) (hd : dot d d = 1) (k r : ℝ) :
    average k a r = average k d r := by
  have h := integral_map (μ := uniform n) (reflect_continuous (a+d)).aemeasurable
    (wave_cont k a r).aestronglyMeasurable
  rw [reflect_invariant] at h
  unfold average
  rw [h]
  apply integral_congr_ae
  filter_upwards with u
  rw [planeCis,planeCis,dotScale,dotScale,reflection_value ha hd]

lemma average_cont (hn : 2 ≤ n) (k : ℝ) (d : Point n) :
    Continuous (average k d) := by
  letI := uniform_prob hn
  have hc : Continuous (Function.uncurry (fun r : ℝ => fun u : Sph n =>
      planeWave k d (r • u.val))) := by
    exact (planeWave_contDiff k d).continuous.comp
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  change Continuous (fun r : ℝ => ∫ u : Sph n, planeWave k d (r • u.val) ∂uniform n)
  simpa only [setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ := uniform n) hc isCompact_univ

lemma average_zero (hn : 2 ≤ n) (k : ℝ) (d : Point n) : average k d 0 = 1 := by
  letI := uniform_prob hn
  simp [average,planeWave,dot]

lemma packet_mean (hn : 2 ≤ n) (hd : dot d d = 1) (k r : ℝ) (A : WavePacket n) :
    (∫ u : Sph n, Runge.packet A k (r • u.val) ∂uniform n) =
      (∑ i, A.amplitude i) * average k d r := by
  letI := uniform_prob hn
  have hi (i : Fin A.count) (_ : i ∈ Finset.univ) :
      Integrable (fun u : Sph n => A.amplitude i *
        planeWave k (A.direction i) (r • u.val)) (uniform n) :=
    (continuous_const.mul (wave_cont k _ r)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold Runge.packet
  rw [integral_finsetSum _ hi,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  exact congrArg (A.amplitude i * ·) (average_eq (A.unit i) hd k r)

lemma mean_error (hn : 2 ≤ n) (hd : dot d d = 1) (A : WavePacket n)
    {c : ℂ} (h : ∀ u : Sph n, ‖Runge.packet A k (r • u.val) - c‖ ≤ ε) :
    ‖(∑ i, A.amplitude i) * average k d r - c‖ ≤ ε := by
  letI := uniform_prob hn
  have hi : Integrable (fun u : Sph n => Runge.packet A k (r • u.val)) (uniform n) :=
    ((Runge.packet_contDiff A k 0).continuous.comp
      (continuous_const.smul continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have he := norm_integral_le_of_norm_le_const (μ := uniform n)
    (f := fun u : Sph n => Runge.packet A k (r • u.val) - c) (ae_of_all _ h)
  rw [integral_sub hi (integrable_const _),packet_mean hn hd] at he
  simpa using he

open scoped ComplexConjugate

lemma average_real (hd : dot d d = 1) (k r : ℝ) :
    conj (average k d r) = average k d r := by
  have hu : dot (-d) (-d) = 1 := by simpa [dot] using hd
  refine Eq.trans ?_ (average_eq hu hd k r)
  unfold average
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with u
  simp [planeWave,← Complex.exp_conj,dot]

def twist (z w : ℂ) : ℂ := z * conj w - w * conj z

lemma scaled_twist (c z w : ℂ) :
    twist (c*z) (c*w) = (c*conj c) * twist z w := by
  simp only [twist,map_mul]
  ring

lemma twist_limit {ι : Type*} {l : Filter ι} {u v : ι → ℂ} {z w : ℂ}
    (hu : Tendsto u l (𝓝 z)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun x => twist (u x) (v x)) l (𝓝 (twist z w)) :=
  (hu.mul hv.star).sub (hv.mul hu.star)

lemma radial_means (hn : 2 ≤ n) (hd : dot d d = 1)
    {f : ℝ → ℂ} {S : Set ℝ}
    (hK : ∀ r ∈ S, 0 ≤ r ∧ ∀ u : Sph n, r • u.val ∈ K)
    (h : ByPackets k K (⟨fun x => f (euclidean x)⟩ : JetField n m))
    (hr : r ∈ S) (hs : s ∈ S) : twist (f r) (f s) = 0 := by
  letI : Nonempty (WavePacket n) := ⟨⟨0,Fin.elim0,Fin.elim0,fun j => j.elim0⟩⟩
  unfold ByPackets at h
  choose! A hA using h
  let c t := ∑ i, (A t).amplitude i
  have ht (a : ℝ) (ha : a ∈ S) :
      Tendsto (fun t => c t * average k d a) (𝓝[>] 0) (𝓝 (f a)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro δ hδ
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with t ht ht'
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (mean_error hn hd (A t) ?_) (show t < δ from ht')
    intro u
    have hu := cm_error_controls_values (hA t ht) _ ((hK a ha).2 u)
    simpa only [escale,ue,mul_one,abs_of_nonneg (hK a ha).1] using hu.le
  have hz := twist_limit (ht _ hr) (ht _ hs)
  exact tendsto_nhds_unique hz (by
    simp only [scaled_twist]
    simp only [twist,average_real hd,mul_comm (average k d r),
      sub_self,mul_zero]
    exact tendsto_const_nhds)

end Closure
end Passive
end
