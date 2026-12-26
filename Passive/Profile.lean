import Passive.ProfileRows

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}
namespace Beam
open Runge

/- Exact radial adjustment with bounded displacement. -/
variable {Q : Block n} {d : Point n} {M : ℕ}

def extra (k c : ℝ) : ℝ := 3 * Real.pi / (k*c)

theorem extra_pos {c : ℝ} (hk : 0 < k) (hc : 0 < c) : 0 < extra k c :=
  div_pos (by positivity) (mul_pos hk hc)

theorem unit_angle {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 3 * Real.pi ∧ cis 1 θ = z := by
  refine ⟨z.arg + 2 * Real.pi, by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos],
    by linarith [Complex.arg_le_pi z], ?_⟩
  have he := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at he
  rw [cis, show I * ((1:ℝ):ℂ) * ((z.arg + 2 * Real.pi : ℝ):ℂ) =
      (z.arg:ℂ) * I + 2 * Real.pi * I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, he]

theorem reach {z : ℂ} {c s : ℝ} (hk : 0 < k) (hc : 0 < c) (hs : c ≤ s)
    (hz : ‖z‖ = 1) (R : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ extra k c ∧ cis k ((R+t)*s) = z := by
  have hp := hc.trans_le hs
  let q := z / cis k (R*s)
  have hq : ‖q‖ = 1 := by simp [q, hz, cis_unit]
  obtain ⟨θ,hθ,hθ',he⟩ := unit_angle hq
  let t := θ/(k*s)
  have ht : 0 ≤ t := div_nonneg hθ (mul_pos hk hp).le
  have ht' : t ≤ extra k c :=
    (div_le_div_of_nonneg_right hθ' (mul_pos hk hp).le).trans
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hk hc)
        (mul_le_mul_of_nonneg_left hs hk.le))
  refine ⟨t, ht, ht', ?_⟩
  have hne : cis k (R*s) ≠ 0 := Complex.exp_ne_zero _
  have he' : cis k ((R+t)*s) = cis 1 θ * cis k (R*s) := by
    simp only [cis, ← Complex.exp_add, t]
    push_cast
    congr 1
    have hkn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hsn : (s:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
    ring
  rw [he', he]
  exact div_mul_cancel₀ z hne

def atten (n : ℕ) (s : ℝ) : ℝ := (1/(1+s)) ^ spread n

theorem atten_bound (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, 0 ≤ t → t < ρ → |atten n t - 1| < η := by
  have hc : ContinuousAt (atten n) 0 := by
    unfold atten
    fun_prop (disch := norm_num)
  obtain ⟨ρ,hρ,h⟩ := Metric.continuousAt_iff.mp hc η hη
  refine ⟨ρ,hρ, fun t ht h' => ?_⟩
  have he : atten n 0 = 1 := by simp [atten]
  simpa only [Real.dist_eq, he] using h (x := t) (by simpa [Real.dist_eq, abs_of_nonneg ht] using h')

theorem placed_focus {y : Point n} {R t : ℝ} {z : ℂ}
    (hR : 0 < R) (ht : 0 ≤ t) (hy : 0 < euclidean y)
    (he : cis k ((R+t)*(euclidean y + dot d y)) = z) (x : Point n) :
    focus k d R ((R+t) • y) x = (atten n (t/R) : ℂ) * (z * wave k y x) := by
  have hr := add_pos_of_pos_of_nonneg hR ht
  have hp : cis k (euclidean ((R+t) • y)) * planeWave k d ((R+t) • y) = z := by
    rw [← he, escale hr.le, planeWave, dot_smul_right, cis, cis, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have ha : (R / euclidean ((R+t) • y)) ^ spread n = atten n (t/R) * weight y := by
    rw [escale hr.le,
      show R / ((R+t) * euclidean y) = 1/(1+t/R) * (euclidean y)⁻¹ by
        field_simp,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hy.le)]
    rfl
  rw [focus, ha, Complex.ofReal_mul, mul_assoc _ (cis _ _) (planeWave _ _ _),
    hp, ray_scale hr, wave]
  ring

theorem weight_bound (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ y ∈ band n, weight y ≤ A := by
  have hc : ContinuousOn weight (band n) :=
    fun y hy => (weight_cont (band_pos hy)).continuousWithinAt
  obtain ⟨A,hA⟩ := (band_compact n).exists_bound_of_continuousOn hc
  refine ⟨|A|+1,by positivity,fun y hy => ?_⟩
  exact (le_abs_self _).trans ((hA y hy).trans ((le_abs_self A).trans (lt_add_one _).le))

theorem point_tolerance (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, 0 ≤ t → t < ρ →
      ∀ y ∈ band n, |atten n t - 1| * weight y < η := by
  obtain ⟨A,hA,ha⟩ := weight_bound n
  obtain ⟨ρ,hρ,h⟩ := atten_bound n (div_pos hη hA)
  refine ⟨ρ,hρ, fun t ht ht' y hy => ?_⟩
  exact (mul_le_mul_of_nonneg_left (ha y hy) (abs_nonneg _)).trans_lt
    ((lt_div_iff₀ hA).mp (h t ht ht'))

theorem point_sample {c η R ρ : ℝ} {y : Point n} {z : ℂ}
    (hk : 0 < k) (hc : 0 < c) (hz : ‖z‖ = 1)
    (hR : 3 * extra k c < R) (hr : extra k c < ρ * R)
    (hy : y ∈ band n) (hs : c ≤ euclidean y + dot d y)
    (htol : ∀ t : ℝ, 0 ≤ t → t < ρ → ∀ u ∈ band n, |atten n t - 1| * weight u < η) :
    ∃ Y : Point n, euclidean (Y - R • y) ≤ 2 * extra k c ∧
      (R/2 ≤ euclidean Y ∧ euclidean Y ≤ 2*R) ∧
      ∀ x : Point n, ‖focus k d R Y x - z * wave k y x‖ < η := by
  have he := extra_pos hk hc
  have hp : 0 < R := by linarith
  obtain ⟨t,ht,ht',h⟩ := reach hk hc hs hz R
  have hu := add_pos_of_pos_of_nonneg hp ht
  refine ⟨(R+t) • y, ?_, ?_, ?_⟩
  · rw [add_smul, add_sub_cancel_left, escale ht]
    nlinarith [hy.2]
  · rw [escale hu.le]
    constructor <;> nlinarith [hy.1,hy.2]
  intro x
  rw [placed_focus hp ht (band_pos hy) h, ← sub_one_mul, norm_mul,
    norm_mul, hz, one_mul, wave_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact htol (t/R) (div_nonneg ht hp.le) ((div_lt_iff₀ hp).mpr (ht'.trans_lt hr)) y hy

theorem mesh (Q : Block n) (B D : ℝ) {δ ρ τ : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hτ : 0 < τ) :
    ∃ M : ℕ, 0 < M ∧ B < radius M ∧ (M:ℝ)⁻¹ < δ ∧
      4*(2*D)+2*B < (M:ℝ)*Q.h ∧ 3*D < radius M ∧ D < ρ*radius M ∧
      Q.pitch M < τ := by
  have ht : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto radius atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ (0:ℕ))).comp ht
  have hi : Tendsto (fun M : ℕ => (M:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ht
  have hp : Tendsto (Q.pitch) atTop (𝓝 0) := by
    unfold Block.pitch
    simpa [div_eq_mul_inv] using hi.const_mul Q.h
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_gt_atTop 0,hr.eventually (eventually_gt_atTop B),
    hi.eventually (gt_mem_nhds hδ),
    (ht.atTop_mul_const Q.hp).eventually (eventually_gt_atTop (4*(2*D)+2*B)),
    hr.eventually (eventually_gt_atTop (3*D)),
    (hr.const_mul_atTop hρ).eventually (eventually_gt_atTop D),
    hp.eventually (gt_mem_nhds hτ)] with M hM hB hi' hlarge hD ht' hp'
  exact ⟨hM,hB,hi',hlarge,hD,ht',hp'⟩

theorem sample (hn : 2 ≤ n) (hk : 0 < k) (hQ : Q.Safe d)
    (z : ℂ) (hz : ‖z‖ = 1) (B δ : ℝ) (hB : 0 < B) (hδ : 0 < δ) :
    ∃ P : Cloud n, P.sparse (rowConstant Q) B δ ∧
      ∀ x, euclidean x ≤ B → ‖P.mean k d x - z * Q.H k x‖ < δ := by
  obtain ⟨hband,c,hc,hphase⟩ := hQ
  have hsmall := half_pos (half_pos hδ)
  obtain ⟨ρ,hρ,htol⟩ := point_tolerance n hsmall
  obtain ⟨τ,hτ,huni⟩ :=
    uniform_wave k (isCompact_closedBall (0 : Point n) B) hsmall
  obtain ⟨M,hM,hR,hinv,hlarge,hex,hr,hmesh⟩ :=
    mesh Q B (extra k c) hδ hρ hτ
  choose Y hy1 hy2 hy3 using fun i : Grid n M =>
    point_sample hk hc hz hex hr (hband (tag_mem Q hM i))
      (hphase _ (tag_mem Q hM i)) htol
  refine ⟨cloud hM Y, cloud_sparse hn hM hB hR hinv hlarge hy1 hy2, ?_⟩
  intro x hx
  have hx' : x ∈ closedBall (0:Point n) B := by
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le _).trans hx
  have hf : ContinuousOn (fun y => z * wave k y x) Q.full :=
    continuousOn_const.mul (Block.wave_contOn hband k x)
  have hEq : Q.avg (fun y => z * wave k y x) = z * Q.H k x := by
    rw [Block.H, Block.avg, Block.avg, integral_const_mul, mul_div_assoc]
  rw [cloud_mean, ← hEq]
  refine lt_of_le_of_lt (grid_compare hM hf ?_) (half_lt_self hδ)
  intro i y hy
  have hd : dist y (Q.tag i) < τ :=
    ((subblock Q hM i).dist hy).trans_lt hmesh
  have hu := huni y (hband (subblock_sub Q hM i hy))
    (Q.tag i) (hband (tag_mem Q hM i)) hd x hx'
  apply (norm_sub_le_norm_sub_add_norm_sub _ (z * wave k (Q.tag i) x) _).trans
  rw [← mul_sub, norm_mul, hz, one_mul, norm_sub_rev (z * wave k (Q.tag i) x)]
  exact ((add_lt_add hu (hy3 i x)).trans_eq (add_halves (δ/2))).le

/-- A continuous angular superposition over a small region of positive volume.
The identical profile is used for every choice of phase, spacing and tolerance. -/
theorem construct {a : Point n} {K : Set (Point n)} {ε : ℝ}
    (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1) (ha : dot a a = 1)
    (hK : IsCompact K) (hε : 0 < ε) : Nonempty (Profile k d a K ε) := by
  obtain ⟨W,hW,hclose⟩ := exists_safe hn hd ha hK (half_pos hε) k
  refine ⟨⟨W.H k, rowConstant W, rowConstant_pos W, ?_, decay hn hk hW.1, sample hn hk hW⟩⟩
  intro x hx
  exact (W.avg_close (Block.wave_contOn hW.1 k x)
    (fun y hy => (hclose y hy x hx).le)).trans_lt (half_lt_self hε)

end Beam

theorem exists_profile {n : ℕ} {k : ℝ} {d a : Point n} {K : Set (Point n)} {ε : ℝ}
    (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1) (ha : dot a a = 1)
    (hK : IsCompact K) (hε : 0 < ε) : Nonempty (Profile k d a K ε) :=
  Beam.construct hn hk hd ha hK hε

end Physical
end Passive
end
