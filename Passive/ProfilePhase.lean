import Passive.ProfileBasics

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}
namespace Beam
open Runge

/- A half-open box and its normalized integral. -/
def tile (b : Point n) (t : ℝ) : Set (Point n) := univ.pi fun i => Ico (b i) (b i+t)

theorem mem_tile {b y : Point n} {t : ℝ} :
    y ∈ tile b t ↔ ∀ i, b i ≤ y i ∧ y i < b i+t := by
  simp [tile, Set.mem_pi]

theorem tile_meas (b : Point n) (t : ℝ) : MeasurableSet (tile b t) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ico

theorem tile_null (b : Point n) (t : ℝ) : volume (frontier (tile b t)) = 0 :=
  Convex.addHaar_frontier volume
    (convex_pi (s := (univ : Set (Fin n))) (t := fun i => Ico (b i) (b i+t))
      (fun _ _ => convex_Ico _ _))

theorem tile_mass (b : Point n) {t : ℝ} (ht : 0 < t) :
    volume.real (tile b t) = t^n := by
  rw [measureReal_def, tile, Real.volume_pi_Ico]
  simp [ENNReal.toReal_pow, ht.le]

theorem tile_finite (b : Point n) (t : ℝ) : volume (tile b t) < ⊤ := by
  rw [tile, Real.volume_pi_Ico]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

def Block.region (Q : Block n) : Set (Point n) := tile Q.b Q.h

theorem Block.sub (Q : Block n) : Q.region ⊆ Q.full := by
  intro y hy
  have h := mem_tile.mp hy
  exact ⟨fun i => (h i).1, fun i => (h i).2.le⟩

def Block.avg (Q : Block n) (f : Point n → ℂ) : ℂ :=
  (∫ y in Q.region, f y) / (Q.h : ℂ)^n

def Block.H (Q : Block n) (k : ℝ) (x : Point n) : ℂ := Q.avg (fun y => wave k y x)

theorem Block.wave_contOn {Q : Block n} (hQ : Q.full ⊆ band n) (k : ℝ) (x : Point n) :
    ContinuousOn (fun y => wave k y x) Q.full := by
  intro y hy
  exact ((wave_cont k (band_pos (hQ hy)) x).comp_of_eq
    (continuousAt_id.prodMk continuousAt_const) rfl).continuousWithinAt

theorem Block.avg_close (Q : Block n) {f : Point n → ℂ} {z : ℂ} {ε : ℝ}
    (hf : ContinuousOn f Q.full) (h : ∀ y ∈ Q.full, ‖f y - z‖ ≤ ε) :
    ‖Q.avg f - z‖ ≤ ε := by
  have hm : volume.real Q.region = Q.h^n := tile_mass Q.b Q.hp
  have he : (∫ y in Q.region, f y - z) =
      (∫ y in Q.region, f y) - (Q.h : ℂ)^n * z := by
    rw [integral_sub ((hf.integrableOn_compact Q.compact).mono_set Q.sub)
      (integrableOn_const (tile_finite _ _).ne), setIntegral_const, hm, Complex.real_smul]
    push_cast
    ring
  have hp : 0 < Q.h := Q.hp
  rw [Block.avg, div_sub' (pow_ne_zero n (show (Q.h : ℂ) ≠ 0 by exact_mod_cast hp.ne')), ← he, norm_div,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  exact (div_le_iff₀ (pow_pos hp n)).mpr ((norm_setIntegral_le_of_norm_le_const
    (tile_finite _ _) (fun y hy => h y (Q.sub hy))).trans_eq (congrArg (ε * ·) hm))

/- An infinitesimal translation of the source changes the angular phase. -/
def tangent (y v : Point n) : Point n :=
  (euclidean y)⁻¹ • v + (-(dot v y / euclidean y) / euclidean y^2) • y

def turn (y v : Point n) : ℝ := dot (tangent y v) v

theorem enorm_deriv {y : Point n} (hy : 0 < euclidean y) (v : Point n) :
    HasDerivAt (fun t : ℝ => euclidean (y + t • v)) (dot v y / euclidean y) 0 := by
  have hq : HasDerivAt (fun t : ℝ => dot (y + t • v) (y + t • v)) (2 * dot v y) 0 := by
    simp_rw [dot_sum, dot_comm y v]
    convert! ((hasDerivAt_const (0 : ℝ) (dot y y)).add
      (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (dot v y))).add
        (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (dot v v)) using 1
    norm_num
  have hp : dot (y + (0:ℝ) • v) (y + (0:ℝ) • v) ≠ 0 := by
    rw [zero_smul, add_zero, ← euclidean_sq]
    exact (pow_pos hy _).ne'
  have h := hq.sqrt hp
  simp only [zero_smul, add_zero] at h
  rw [show dot v y / euclidean y = 2 * dot v y / (2 * euclidean y) by field_simp]
  exact h

theorem ray_deriv {y : Point n} (hy : 0 < euclidean y) (v : Point n) :
    HasDerivAt (fun t : ℝ => ray (y + t • v)) (tangent y v) 0 := by
  have hp : euclidean (y + (0:ℝ) • v) ≠ 0 := by simpa using hy.ne'
  have hv : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  simpa only [Pi.inv_apply, zero_smul, add_zero, tangent] using! ((enorm_deriv hy v).inv hp).smul hv

theorem turn_range {y v : Point n} (hv : dot v v = 1) (hy : y ∈ band n)
    (h : y ∉ Submodule.span ℝ ({v} : Set (Point n))) :
    0 < turn y v ∧ turn y v ≤ 2 := by
  have hp := band_pos hy
  have he : turn y v = (euclidean y ^ 2 - (dot v y)^2) / euclidean y^3 := by
    rw [turn, tangent, dot_add, dot_smul, dot_smul, dot_comm y v, hv]
    field_simp
    ring
  rw [he]
  refine ⟨div_pos (sub_pos.mpr (perp_pos hv h)) (pow_pos hp _), ?_⟩
  rw [div_le_iff₀ (pow_pos hp _)]
  nlinarith [mul_le_mul_of_nonneg_right hy.1 (sq_nonneg (euclidean y)),
    sq_nonneg (dot v y)]

def gain (v y : Point n) : ℂ := cis 1 (turn y v)
def damp (v y : Point n) : ℂ := (gain v y + 1)/2

theorem gain_cont {v y : Point n} (hy : 0 < euclidean y) : ContinuousAt (gain v) y := by
  have h := econt.continuousAt (x := y)
  have hne := hy.ne'
  have hd : ContinuousAt (fun u => dot v u) y :=
    (dot_cont (n:=n)).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have ht : ContinuousAt (fun u => tangent u v) y := by
    unfold tangent
    exact ((h.inv₀ hne).smul continuousAt_const).add
      (((hd.div h hne).neg.div (h.pow 2) (pow_ne_zero _ hne)).smul continuousAt_id)
  have hturn : ContinuousAt (fun u => turn u v) y :=
    (dot_cont (n:=n)).continuousAt.comp (ht.prodMk continuousAt_const)
  unfold gain cis
  fun_prop

theorem gain_ne {y v : Point n} (hv : dot v v = 1) (hy : y ∈ band n)
    (h : y ∉ Submodule.span ℝ ({v} : Set (Point n))) : gain v y ≠ 1 := by
  obtain ⟨hp,hle⟩ := turn_range hv hy h
  intro he
  have hex : Complex.exp (I * (turn y v : ℂ)) = Complex.exp 0 := by
    simpa [gain, cis] using he
  have h0 : -Real.pi < (0:ℂ).im := by simpa using Real.pi_pos
  have hi : (I * (turn y v : ℂ)).im = turn y v := by simp
  have hb := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by rw [hi]; linarith [Real.pi_pos]) (by rw [hi]; exact hle.trans Real.two_le_pi)
    h0 (by simpa using Real.pi_pos.le) hex
  exact hp.ne' (by simpa using congrArg Complex.im hb)

theorem damp_le (v y : Point n) : ‖damp v y‖ ≤ 1 := by
  rw [damp, norm_div, Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  simpa [gain, cis_unit, one_add_one_eq_two] using norm_add_le (gain v y) (1 : ℂ)

theorem damp_lt {y v : Point n} (hv : dot v v = 1) (hy : y ∈ band n)
    (h : y ∉ Submodule.span ℝ ({v} : Set (Point n))) : ‖damp v y‖ < 1 := by
  have hn : ‖gain v y‖ = 1 := cis_unit _ _
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (gain_ne hv hy h))
  have he : ‖gain v y + 1‖^2 + ‖gain v y - 1‖^2 = 2 * (‖gain v y‖^2 + 1) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [damp, norm_div, Complex.norm_ofNat]
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2)]
  nlinarith

def step (k : ℝ) (x : Point n) := -(k * euclidean x)⁻¹
def osc (k : ℝ) (x y : Point n) := planeWave k (-ray y) x
def ratio (k : ℝ) (x v y : Point n) :=
  cis 1 (dot (slope (fun t : ℝ => ray (y + t • v)) 0 (step k x)) (ray x))

theorem step_lim {X : ℕ → Point n} (hk : 0 < k)
    (hx : Tendsto (fun j => euclidean (X j)) atTop atTop) :
    Tendsto (fun j => step k (X j)) atTop (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa [step, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (hx.const_mul_atTop hk)).neg
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with j hj
  exact neg_ne_zero.mpr (inv_ne_zero (mul_pos hk hj).ne')

theorem ratio_lim {X : ℕ → Point n} {v y : Point n}
    (hk : 0 < k) (hy : 0 < euclidean y)
    (hx : Tendsto (fun j => euclidean (X j)) atTop atTop)
    (hv : Tendsto (fun j => ray (X j)) atTop (𝓝 v)) :
    Tendsto (fun j => ratio k (X j) v y) atTop (𝓝 (gain v y)) := by
  have hr := (hasDerivAt_iff_tendsto_slope.mp (ray_deriv hy v)).comp (step_lim hk hx)
  have hdot := (dot_cont (n:=n)).continuousAt.tendsto.comp (hr.prodMk_nhds hv)
  have he : Continuous (cis 1) := by unfold cis; fun_prop
  exact he.continuousAt.tendsto.comp hdot

theorem osc_step (k : ℝ) {x : Point n} (hx : 0 < euclidean x) (v y : Point n) :
    osc k x (y + step k x • v) = ratio k x v y * osc k x y := by
  rw [osc, ratio, osc, slope_def_module, sub_zero, zero_smul, add_zero, dot_smul, dot_sub]
  rw [cis, planeWave, planeWave, dot_neg, dot_neg, ← Complex.exp_add]
  congr 1
  have hd (u : Point n) : euclidean x * dot u (ray x) = dot u x := by
    rw [← dot_smul_right, ray_recover hx]
  rw [show (step k x)⁻¹ = -(k * euclidean x) by simp [step]]
  rw [neg_mul, mul_assoc k (euclidean x), mul_sub (euclidean x), hd, hd]
  push_cast
  ring

end Beam
end Physical
end Passive
end
