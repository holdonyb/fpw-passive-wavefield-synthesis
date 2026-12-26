import Passive.AnnihilatorField

/-! An exact identity for the jump of a radial derivative across one sphere. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open TraceAux

lemma pow_n_split (hn : 2 ≤ n) (x : ℝ) : x^n = x^(n-2) * x^2 := by
  rw [← pow_add,Nat.sub_add_cancel hn]

lemma pow_pred_split (hn : 2 ≤ n) (x : ℝ) : x^(n-1) = x^(n-2) * x := by
  rw [← pow_succ]
  congr 1
  omega

lemma radial_factor (hn : 2 ≤ n) (x : Point n) (u : Sph n)
    (hd : 0 < euclidean (x-u.val)) :
    (poisson x u + Spherical.weak x u) * (euclidean (x-u.val))^n =
      2*(dot x x - dot x u.val) := by
  rw [add_mul, poisson, div_mul_cancel₀ _ (pow_ne_zero _ hd.ne'),
    Spherical.weak,pow_n_split hn,inv_mul_cancel_left₀ (pow_ne_zero _ hd.ne'),
    Spherical.e_sub_sq,euclidean_sq]
  ring

lemma ray_factor (hn : 2 ≤ n) (b : Ball n) {x : Point n} (u : Sph n)
    (hd : 0 < euclidean (x-u.val)) :
    2 * dot (ray (rim b x - rim b u.val)) (b.radius • x) =
      (poisson x u + Spherical.weak x u) * b.radius * euclidean (x-u.val)^(n-1) := by
  rw [rayEval,delta_len,delta_eq,coord_rim,Runge.dot_smul,
    Runge.dot_comm,Runge.dot_smul,Runge.dot_comm,dotMinus,Runge.dot_comm u.val,
    ← mul_div_assoc,← mul_assoc 2, mul_comm (2 : ℝ) b.radius]
  have ha := b.radius_pos
  have h := radial_factor hn x u hd
  rw [pow_n_split hn] at h
  rw [pow_pred_split hn]
  field_simp
  linear_combination -h

lemma slope_eq (R : Radial n k) (hn : 2 ≤ n) (b : Ball n) {x : Point n} (u : Sph n)
    (hd : 0 < euclidean (x-u.val)) :
    (2*(b.radius:ℂ)^(n-2)) *
      D (b.radius • x) (pole R (rim b u.val)) (rim b x) =
    - ((poisson x u + Spherical.weak x u : ℝ) : ℂ) * A R b (euclidean (x-u.val)) := by
  have ha := b.radius_pos
  have hy : 0 < euclidean (rim b x - rim b u.val) := by
    rw [delta_len,coord_rim]
    positivity
  have hh := congrArg Complex.ofReal (ray_factor hn b u hd)
  push_cast at hh
  rw [pole_d R hy,delta_len,coord_rim,A,lead,complete,
    if_neg (mul_pos ha hd).ne']
  push_cast
  rw [mul_pow,show (b.radius:ℂ)^(n-1) = (b.radius:ℂ)^(n-2)*b.radius by
    rw [← pow_succ]; congr 1; omega]
  linear_combination (b.radius:ℂ)^(n-2) * deriv R.f (b.radius * euclidean (x-u.val)) * hh

lemma mirror_poisson (hn : 2 ≤ n) {x : Point n} (hx : 1 < euclidean x) (u : Sph n) :
    scale x ^ (n-2) * poisson (reflect x) u = -poisson x u := by
  have h := zero_lt_one.trans hx
  have hp := scale_pos hx
  have hd := Spherical.dist_pos hx u
  rw [poisson,poisson,reflect_dist hx,←euclidean_sq,reflect_len hx,←euclidean_sq,
    mul_pow,pow_n_split hn (scale x)]
  field_simp
  simp only [scale]
  field_simp
  ring

lemma mirror_weak {x : Point n} (hx : 1 < euclidean x) (u : Sph n) :
    scale x ^ (n-2) * Spherical.weak (reflect x) u = Spherical.weak x u := by
  have hp := scale_pos hx
  rw [Spherical.weak,Spherical.weak,reflect_dist hx,mul_pow,mul_inv,
    ←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hp.ne'),one_mul]

variable (R : Radial n k) (b : Ball n)

def slope (w : Point n → ℂ) (x : Point n) : ℂ :=
  2 * (b.radius : ℂ)^(n-2) * D (b.radius • x) w (rim b x)

def jump (w : Point n → ℂ) (x : Point n) : ℂ :=
  (scale x : ℂ)^(n-2) * slope b w (reflect x) - slope b w x

lemma kernel_jump (hn : 2 ≤ n) {x : Point n} (hx : 1 < euclidean x) (u : Sph n) :
    jump b (pole R (rim b u.val)) x - 2*(poisson x u:ℂ) * A R b (euclidean (x-u.val)) =
    ((poisson x u - Spherical.weak x u : ℝ) : ℂ) *
      (A R b (euclidean (reflect x-u.val)) - A R b (euclidean (x-u.val))) := by
  have hd := Spherical.dist_pos hx u
  have hr : 0 < euclidean (reflect x-u.val) := by
    rw [reflect_dist hx]
    exact mul_pos (scale_pos hx) hd
  have hp := congrArg Complex.ofReal (mirror_poisson hn hx u)
  have hw := congrArg Complex.ofReal (mirror_weak hx u)
  push_cast at hp hw
  rw [jump,slope,slope,slope_eq R hn b u hr,slope_eq R hn b u hd]
  push_cast
  linear_combination - A R b (euclidean (reflect x-u.val)) * (hp + hw)

variable (S : SphereData n) (f : Density n)

lemma slope_avg {x : Point n} (hx : rim b x ∈ away b) :
    slope b (single R S b f) x =
      ∫ u : Sph n, f u * slope b (pole R (rim b u.val)) x ∂S.μ := by
  rw [slope,single_D R S b f hx,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [slope,mul_left_comm]

lemma slope_int {x : Point n} (hx : rim b x ∈ away b) :
    Integrable (fun u : Sph n => f u * slope b (pole R (rim b u.val)) x) S.μ := by
  apply ((single_D_int R S b f hx (b.radius • x)).const_mul
    (2 * (b.radius : ℂ)^(n-2))).congr
  filter_upwards with u
  rw [slope,mul_left_comm]

lemma jump_error_eq (hn : 2 ≤ n) {x : Point n} (hx : 1 < euclidean x) :
    jump b (single R (data hn) b f) x -
      2 * (∫ u, Spherical.layer poisson (Spherical.amp (A R b) f) x u ∂Spherical.uniform n) =
    ∫ u : Sph n, ((poisson x u - Spherical.weak x u : ℝ) : ℂ) *
      (A R b (euclidean (reflect x-u.val)) - A R b (euclidean (x-u.val))) * f u
        ∂Spherical.uniform n := by
  have h1 := outer_away _ (rim_outside b hx)
  have h2 := away_inner (reflect_inside b hx)
  have h3 := Spherical.layer_integrable (Spherical.amp_cont (A_cont R b) f.continuous)
    (Spherical.poisson_bound hn hx.le)
  have h4 := (slope_int R b (data hn) f h2).const_mul ((scale x:ℂ)^(n-2))
  have h5 := slope_int R b (data hn) f h1
  rw [jump,slope_avg R b _ _ h2,slope_avg R b _ _ h1,
    ← integral_const_mul,← integral_const_mul,← integral_sub h4 h5]
  refine (integral_sub (h4.sub h5) (h3.const_mul 2)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with u
  rw [← kernel_jump R b hn hx u]
  simp only [Pi.sub_apply,jump,Spherical.layer,Spherical.amp,Spherical.sep]
  ring
end Boundary
end Passive
end
