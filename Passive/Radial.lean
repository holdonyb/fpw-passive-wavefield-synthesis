import Passive.RadialLog

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}

namespace RadialKernel

variable {a r t x y : ℝ} {m : ℕ}

def exponent (n : ℕ) : ℝ := ((n:ℝ) - 3) / 2

def normalize (n : ℕ) : ℂ := (Real.Gamma ((n:ℝ)-1) : ℂ)⁻¹

/-- Flux normalization is chosen independently of the frequency. -/
def outgoing (n : ℕ) (k r : ℝ) : ℂ := normalize n * laplace (exponent n) k 0 r

def amplitude (n : ℕ) (k : ℝ) : ℂ :=
  normalize n * ((Real.Gamma (exponent n + 1) : ℂ) * aux (exponent n) k 0 0)

lemma exponent_gt (hn : 2 ≤ n) : -1 < exponent n := by
  unfold exponent
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma gamma_ne {t : ℝ} (ht : 0 < t) : (Real.Gamma t : ℂ) ≠ 0 := by
  exact_mod_cast (Real.Gamma_pos_of_pos ht).ne'

lemma normalize_identity (hn : 2 ≤ n) : normalize n * (Real.Gamma ((n:ℝ)-1) : ℂ) = 1 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact inv_mul_cancel₀ (gamma_ne (by linarith))

lemma amplitude_ne (hn : 2 ≤ n) (hk : 0 < k) : amplitude n k ≠ 0 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold amplitude normalize aux
  rw [pow_zero, one_mul, Complex.cpow_def_of_ne_zero
    (Complex.slitPlane_ne_zero (shift_mem_of_k hk 0))]
  exact mul_ne_zero (inv_ne_zero (gamma_ne (by linarith)))
    (mul_ne_zero (gamma_ne (by linarith [exponent_gt hn])) (Complex.exp_ne_zero _))

lemma outgoing_deriv (hn : 2 ≤ n) (hk : 0 < k) (hr : 0 < r) :
    deriv (outgoing n k) r = normalize n * laplace (exponent n) k 1 r :=
  lag_derivative (exponent_gt hn) hk 0 hr

lemma outgoing_smooth (hn : 2 ≤ n) (hk : 0 < k) :
    ContDiffOn ℝ ∞ (outgoing n k) (Ioi 0) :=
  contDiffOn_const.mul (laplace_smooth (exponent_gt hn) hk 0)

lemma outgoing_ode (hn : 2 ≤ n) (hk : 0 < k) (hr : 0 < r) :
    deriv (deriv (outgoing n k)) r + (((n : ℂ) - 1) / r) * deriv (outgoing n k) r +
    (k : ℂ)^2 * outgoing n k r = 0 := by
  have he : (n:ℂ) - 1 = 2*(exponent n:ℂ)+2 := by
    unfold exponent
    push_cast
    ring
  rw [he]
  exact lag_ode (exponent_gt hn) hk (normalize n) hr

lemma outgoing_nearD (hn : 2 ≤ n) (hk : 0 < k) :
    Tendsto (fun r : ℝ => (r:ℂ)^(n-1) * deriv (outgoing n k) r)
      (𝓝[>] 0) (𝓝 (-1)) := by
  have ha := exponent_gt hn
  have h := (laplace_near (m := 1) ha hk (by norm_num; linarith)).const_mul (normalize n)
  have he : 2*exponent n + ((1:ℕ):ℝ) + 1 = (n:ℝ) - 1 := by
    unfold exponent
    push_cast
    ring
  simp only [he, pow_one, neg_one_mul, mul_neg, normalize_identity hn] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have he' : (n:ℝ) - 1 = ((n-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [he', Real.rpow_natCast, Complex.ofReal_pow, outgoing_deriv hn hk hr, mul_left_comm]

lemma outgoing_nearHigh (hn : 3 ≤ n) (hk : 0 < k) :
    Tendsto (fun r : ℝ => ((n:ℂ)-2) * (r:ℂ)^(n-2) * outgoing n k r)
      (𝓝[>] 0) (𝓝 1) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 ≤ exponent n := by unfold exponent; linarith
  have ha' := exponent_gt (n := n) (by omega)
  have h := ((laplace_near (m := 0) ha' hk (by simpa)).const_mul
    ((n:ℂ)-2)).const_mul (normalize n)
  have he : 2*exponent n + ((0:ℕ):ℝ) + 1 = (n:ℝ) - 2 := by
    unfold exponent
    push_cast
    ring
  simp only [he, pow_zero, one_mul] at h
  have hg : ((n:ℂ)-2) * (Real.Gamma ((n:ℝ)-2):ℂ) =
      (Real.Gamma ((n:ℝ)-1):ℂ) := by
    rw [show (n:ℝ)-1 = ((n:ℝ)-2) + 1 by ring,
      Real.Gamma_add_one (by linarith : (n:ℝ)-2 ≠ 0)]
    push_cast
    rfl
  rw [hg, normalize_identity (by omega : 2 ≤ n)] at h
  refine h.congr' ?_
  filter_upwards with r
  have he' : (n:ℝ) - 2 = ((n-2:ℕ):ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [he', Real.rpow_natCast, Complex.ofReal_pow, outgoing]
  ring

lemma outgoing_nearTwo (hk : 0 < k) :
    Tendsto (fun r : ℝ => outgoing 2 k r / (-(Real.log r : ℂ))) (𝓝[>] 0) (𝓝 1) := by
  refine near_log_of_near_deriv (fun r hr => ?_) ?_
  · exact ((laplace_hasDerivAt (exponent_gt (le_refl 2)) hk 0 hr).const_mul
      (normalize 2)).differentiableAt
  · simpa using outgoing_nearD (le_refl 2) hk

lemma spread_eq (n : ℕ) : spread n = exponent n + 1 := by
  unfold spread exponent
  ring

lemma outgoing_far (hn : 2 ≤ n) (hk : 0 < k) :
    Tendsto (fun r : ℝ => outgoingScale n k r * outgoing n k r)
      atTop (𝓝 (amplitude n k)) := by
  refine ((laplace_far (exponent_gt hn) hk 0).const_mul (normalize n)).congr' ?_
  filter_upwards with r
  rw [outgoingScale, spread_eq, outgoing, mul_left_comm]

lemma outgoing_farD (hn : 2 ≤ n) (hk : 0 < k) :
    Tendsto (fun r : ℝ => outgoingScale n k r * deriv (outgoing n k) r)
      atTop (𝓝 (I*k*amplitude n k)) := by
  have h : normalize n * ((Real.Gamma (exponent n + 1) : ℂ) * aux (exponent n) k 1 0)
      = I*k*amplitude n k := by
    simp only [amplitude, aux, pow_zero, pow_one, rate, Complex.ofReal_zero, sub_zero]
    ring
  rw [← h]
  refine ((laplace_far (exponent_gt hn) hk 1).const_mul (normalize n)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [outgoingScale, spread_eq, outgoing_deriv hn hk hr, mul_left_comm]

def build (hn : 2 ≤ n) (hk : 0 < k) : Radial n k where
  f := outgoing n k
  c := amplitude n k
  c_ne := amplitude_ne hn hk
  smooth := outgoing_smooth hn hk
  ode := fun _ hr => outgoing_ode hn hk hr
  nearD := outgoing_nearD hn hk
  nearHigh := fun hn' => outgoing_nearHigh hn' hk
  nearTwo := by
    intro h
    subst n
    exact outgoing_nearTwo hk
  far := outgoing_far hn hk
  farD := outgoing_farD hn hk

end RadialKernel

/-- Flux-normalized outgoing radial solution in every dimension at least two. -/
theorem exists_radial {n : ℕ} (hn : 2 ≤ n) {k : ℝ} (hk : 0 < k) : Nonempty (Radial n k) :=
  ⟨RadialKernel.build hn hk⟩

end Physical
end Passive
end
