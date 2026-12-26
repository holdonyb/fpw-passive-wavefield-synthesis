import Passive.PhysGeometry

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}

namespace Layer
namespace Interior
variable {r t s : ℝ} {m : ℕ} {x y u v : Point n}

/-- Reflection in the hyperplane orthogonal to w, using the physical dot product. -/
def flip (w : Point n) : Point n →ₗ[ℝ] Point n where
  toFun z := z - ((2 * dot w z) / dot w w) • w
  map_add' z z' := by
    rw [dotSum, mul_add, add_div, add_smul]
    abel
  map_smul' c z := by
    simp only [RingHom.id_apply, dotScale, smul_sub, smul_smul]
    rw [← mul_div_assoc, mul_left_comm]

lemma flip_apply (w z : Point n) :
    flip w z = z - ((2 * dot w z) / dot w w) • w := rfl

lemma dot_ne {w : Point n} (hw : w ≠ 0) : dot w w ≠ 0 := by
  rw [← euclidean_sq]
  exact pow_ne_zero _ (epos hw).ne'

lemma flip_dot (w x y : Point n) : dot (flip w x) y = dot x (flip w y) := by
  rw [flip_apply, flip_apply, dotMinus, dotDiff, Runge.dot_smul, dotScale,
    Runge.dot_comm x w]
  ring

lemma flip_flip {w : Point n} (hw : w ≠ 0) (x : Point n) : flip w (flip w x) = x := by
  rw [flip_apply, flip_apply, dotDiff, dotScale]
  have h : 2 * (dot w x - 2 * dot w x / dot w w * dot w w) / dot w w =
      -(2 * dot w x / dot w w) := by
    field_simp [dot_ne hw]
    ring
  rw [h, neg_smul, sub_neg_eq_add, sub_add_cancel]

lemma flip_unit {u v : Point n} (hu : dot u u = 1) (hv : dot v v = 1) (hne : u ≠ v) :
    flip (u-v) u = v := by
  have h : 2 * dot (u-v) u = dot (u-v) (u-v) := by
    rw [dotMinus, dotMinus, dotDiff, dotDiff, hu, hv, Runge.dot_comm v u]
    ring
  rw [flip_apply, h, div_self (dot_ne (sub_ne_zero.mpr hne)), one_smul, sub_sub_cancel]

lemma flip_vol {w : Point n} (hw : w ≠ 0) :
    volume.map (flip w) = (volume : Measure (Point n)) := by
  have hf : (flip w).comp (flip w) = LinearMap.id := by
    ext x i
    simp [flip_flip hw]
  have hd : LinearMap.det (flip w) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hf, LinearMap.det_id]
  have ha : |LinearMap.det (flip w)| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, hd, Real.sqrt_one]
  have hne : LinearMap.det (flip w) ≠ 0 := by
    exact abs_ne_zero.mp (by rw [ha]; norm_num)
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne, abs_inv, ha]
  simp

def multiplier (G : Point n → ℂ) (k : ℝ) (u : Point n) : ℂ :=
  ∫ y, G y * planeWave (-k) u y

lemma multiplier_constant {G : Point n → ℂ} (hG : Continuous G)
    (hGr : ∀ x y, dot x x = dot y y → G x = G y)
    (k : ℝ) (hu : dot u u = 1) (hv : dot v v = 1) :
    multiplier G k u = multiplier G k v := by
  by_cases h : u = v
  · rw [h]
  have hw := sub_ne_zero.mpr h
  have h₀ := integral_map_of_stronglyMeasurable (μ := volume)
    (flip (u-v)).continuous_of_finiteDimensional.measurable
    (hG.mul (planeWave_contDiff (-k) u).continuous).stronglyMeasurable
  rw [flip_vol hw] at h₀
  unfold multiplier
  refine h₀.trans (integral_congr_ae ?_)
  filter_upwards with y
  have h₁ := hGr (flip (u-v) y) y (by rw [flip_dot, flip_flip hw])
  change G (flip _ y) * planeWave (-k) u (flip _ y) = G y * planeWave (-k) v y
  rw [h₁, planeWave, planeWave, ← flip_dot, flip_unit hu hv h]

def probe (b : ContDiffBump (0:ℝ)) (x : Point n) : ℂ := b (dot x x)

lemma probe_smooth (b : ContDiffBump (0:ℝ)) (m : ℕ) :
    ContDiff ℝ m (probe b : Point n → ℂ) := by
  have h : ContDiff ℝ m (fun y : Point n => dot y y) := by unfold dot; fun_prop
  exact Complex.ofRealCLM.contDiff.comp (b.contDiff.comp h)

lemma probe_support (b : ContDiffBump (0:ℝ)) (hr : 0 < r) (hb : b.rOut = r^2) :
    Function.support (probe b : Point n → ℂ) ⊆ ball (0:Point n) r := by
  intro y hy
  rw [mem_ball, dist_zero_right]
  refine (norm_le_e y).trans_lt ?_
  by_contra! h
  have hle : b.rOut ≤ dist (dot y y) (0:ℝ) := by
    rw [dist_zero_right, Real.norm_eq_abs, ← euclidean_sq, abs_of_nonneg (sq_nonneg _), hb]
    exact pow_le_pow_left₀ hr.le h 2
  exact hy (by simp [probe, b.zero_of_le_dist hle])

lemma probe_one (b : ContDiffBump (0:ℝ)) :
    probe b (0:Point n) = 1 := by
  have h : b 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  simp [probe, dot, h]

lemma probe_compact (b : ContDiffBump (0:ℝ)) (hr : 0 < r) (hb : b.rOut = r^2) :
    HasCompactSupport (probe b : Point n → ℂ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    ((probe_support b hr hb).trans ball_subset_closedBall)

lemma probe_nonzero (b : ContDiffBump (0:ℝ)) (hr : 0 < r) (hb : b.rOut = r^2)
    (hp : ∀ x ∈ ball (0:Point n) r, 0 < (planeWave (-k) u x).re) :
    multiplier (probe b) k u ≠ 0 := by
  let F (x : Point n) := probe b x * planeWave (-k) u x
  have hc : Continuous F := (probe_smooth b 0).continuous.mul
    (planeWave_contDiff (-k) u).continuous
  have hi : Integrable F :=
    hc.integrable_of_hasCompactSupport ((probe_compact b hr hb).mul_right
      (f' := planeWave (-k) u))
  have h₀ : 0 ≤ (fun x : Point n => (F x).re) := by
    intro x
    by_cases h : probe b x = 0
    · simp [F, h]
    have hx := hp x (probe_support b hr hb (Function.mem_support.mpr h))
    change 0 ≤ (F x).re
    simp only [F, probe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_nonneg b.nonneg hx.le
  have h₁ : (F 0).re ≠ 0 := by
    simp [F, probe_one, planeWave, dot]
  have hpos : 0 < ∫ x, (F x).re := integral_pos_of_integrable_nonneg_nonzero
    (Complex.continuous_re.comp hc) hi.re h₀ h₁
  have he : (∫ x, (F x).re) = (∫ x, F x).re := integral_re hi
  rw [he] at hpos
  intro h
  change (∫ x, F x) = 0 at h
  simp [h] at hpos

/-- A smooth radial convolution kernel with a fixed nonzero multiplier on the
frequency sphere. Both the support radius and all jet constants are independent
of the wave packet. -/
structure Probe (n : ℕ) (k : ℝ) where
  G : Point n → ℂ
  R : ℝ
  c : ℂ
  pos : 0 < R
  nz : c ≠ 0
  smooth : ∀ m : ℕ, ContDiff ℝ m G
  compact : HasCompactSupport G
  supp : tsupport G ⊆ closedBall 0 R
  mult : ∀ u, dot u u = 1 → multiplier G k u = c

def axis (hn : 2 ≤ n) : Runge.Direction n :=
  ⟨Runge.unitAxis ⟨0, by omega⟩, Runge.dot_unitAxis_self _⟩

lemma exists_probe (hn : 2 ≤ n) (k : ℝ) : Nonempty (Probe n k) := by
  let u := axis hn
  have hc := Complex.continuous_re.comp (planeWave_contDiff (-k) u.val).continuous
  have h : ∀ᶠ x in 𝓝 (0:Point n), 0 < (planeWave (-k) u.val x).re :=
    continuousAt_const.eventually_lt hc.continuousAt (by simp [planeWave, dot])
  obtain ⟨r, hr, hp⟩ := Metric.mem_nhds_iff.mp h
  have hsq := sq_pos_of_pos hr
  let b : ContDiffBump (0:ℝ) := ⟨r^2/2, r^2, half_pos hsq, half_lt_self hsq⟩
  refine ⟨⟨probe b, r, multiplier (probe b) k u.val, hr,
    probe_nonzero b hr rfl (fun x hx => hp hx), probe_smooth b, probe_compact b hr rfl,
    ?_, ?_⟩⟩
  · exact closure_minimal ((probe_support b hr rfl).trans ball_subset_closedBall)
      isClosed_closedBall
  · intro v hv
    exact multiplier_constant (probe_smooth b 0).continuous
      (fun x y he => by rw [probe, probe, he]) k hv u.property

end Interior
end Layer
end Physical
end Passive
end
