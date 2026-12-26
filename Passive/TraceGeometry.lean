import Passive.TraceAmplitudes

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

namespace TraceAux

/-! # Centered and rescaled exterior geometry -/

def coord (b : Ball n) (x : Point n) : Point n := b.radius⁻¹ • (x-b.center)

theorem coord_rim (b : Ball n) (u : Point n) : coord b (rim b u) = u := by
  rw [coord, rim, add_sub_cancel_left, inv_smul_smul₀ b.radius_pos.ne']

theorem coord_out {b : Ball n} {x : Point n} (hx : x ∈ outside b) :
    1 < euclidean (coord b x) := by
  rw [coord, escale, abs_of_pos (inv_pos.mpr b.radius_pos), ← div_eq_inv_mul,
      one_lt_div b.radius_pos]
  exact hx

theorem coord_lim (b : Ball n) (v : Sph n) :
    Tendsto (coord b) (𝓝[outside b] (rim b v.val))
      (𝓝[{x | 1 < euclidean x}] v.val) := by
  have hc : Continuous (coord b) := continuous_const.smul (continuous_id.sub continuous_const)
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,?_⟩
  · simpa only [coord_rim] using
      (hc.tendsto (rim b v.val)).mono_left (nhdsWithin_le_nhds (s := outside b))
  · filter_upwards [self_mem_nhdsWithin] with x hx using coord_out hx

theorem ext_ne (b : Ball n) (v : Sph n) :
    (𝓝[outside b] (rim b v.val)).NeBot := by
  let γ : ℝ → Point n := fun r => rim b (r • v.val)
  have hγ : Continuous γ := by unfold γ rim; fun_prop
  have he : Tendsto γ (𝓝[>] 1) (𝓝[outside b] (rim b v.val)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · have h : γ 1 = rim b v.val := by simp [γ]
      rw [← h]
      exact (hγ.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hp : 1 < r := hr
      change b.radius < euclidean (rim b (r • v.val)-b.center)
      rw [rim, add_sub_cancel_left, escale, escale, ue, mul_one,
        abs_of_pos b.radius_pos, abs_of_pos (lt_trans zero_lt_one hp)]
      exact lt_mul_of_one_lt_right b.radius_pos hp
  exact he.neBot

theorem delta_eq (b : Ball n) (x u : Point n) :
    x-rim b u = b.radius • (coord b x-u) := by
  rw [coord, smul_sub, smul_inv_smul₀ b.radius_pos.ne', rim, sub_add_eq_sub_sub]

theorem delta_len (b : Ball n) (x u : Point n) :
    euclidean (x-rim b u) = b.radius * euclidean (coord b x-u) := by
  rw [delta_eq, escale, abs_of_pos b.radius_pos]

theorem delta_pos {b : Ball n} {x : Point n} (hx : x ∈ outside b) (u : Sph n) :
    0 < euclidean (coord b x-u.val) := by
  have h := rimAway hx u
  rw [delta_len] at h
  exact pos_of_mul_pos_right h b.radius_pos.le

theorem delta_ray (b : Ball n) (x : Point n) (u : Sph n) :
    dot (ray (x-rim b u.val)) u.val =
      (dot (coord b x) u.val - 1) / euclidean (coord b x-u.val) := by
  rw [rayEval, delta_len, delta_eq, Runge.dot_smul, dotMinus, u.property,
    mul_div_mul_left _ _ b.radius_pos.ne']

theorem twice_proj (x : Point n) (u : Sph n) :
    2 * (dot x u.val - 1) = dot x x - 1 - euclidean (x-u.val)^2 := by
  rw [euclidean_sq, dotMinus, dotDiff, dotDiff, u.property, Runge.dot_comm u.val x]
  ring

theorem dip_alg (hn : 2 ≤ n) (a d s p f : ℂ) (hd : d ≠ 0) (he : 2*s = p-d^2) :
    -2*a^(n-1)*(s/d*f) =
      p/d^n*(-((a*d)^(n-1)*f)) - (-((a*d)^(n-1)*f))/d^(n-2) := by
  have hp : p = 2*s + d^2 := by rw [he, sub_add_cancel]
  have h1 : d^(n-1) = d^(n-2)*d := by rw [← pow_succ, show n-2+1=n-1 by omega]
  have h2 : d^n = d^(n-2)*d^2 := by rw [← pow_add, Nat.sub_add_cancel hn]
  rw [hp, mul_pow, h1, h2]
  field_simp
  ring

def unitMode (n : ℕ) : ℂ := if n = 2 then 1 else 0

variable (R : Radial n k)

theorem mono_alg (hn : 2 ≤ n) (a d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    monoWt n a * R.f (a*d) = companion R (a*d) / (d:ℂ)^(n-2) - unitMode n := by
  by_cases ht : n = 2
  · subst n
    simp [monoWt, companion, unitMode]
  · have hn' : 3 ≤ n := by omega
    rw [monoWt, unitMode, if_neg ht, companion, if_pos hn', complete,
      if_neg (mul_pos ha hd).ne', Complex.ofReal_mul, mul_pow, sub_zero]
    have h := Complex.ofReal_ne_zero.mpr hd.ne'
    field_simp

def correction (b : Ball n) (x : Point n) : ℂ :=
  centWt R b.radius * pole R b.center x - unitMode n

theorem dip_ident (hn : 2 ≤ n) {b : Ball n} {x : Point n} (hx : x ∈ outside b)
    (u : Sph n) :
    dipWt n b.radius * D u.val (pole R (rim b u.val)) x =
      (poisson (coord b x) u : ℂ) * lead R (b.radius * euclidean (coord b x-u.val)) -
      lead R (b.radius * euclidean (coord b x-u.val)) /
        (euclidean (coord b x-u.val) : ℂ)^(n-2) := by
  have hd := delta_pos hx u
  rw [dipWt, pole_d R (rimAway hx u), delta_ray, delta_len, poisson, lead, complete,
      if_neg (mul_pos b.radius_pos hd).ne', Complex.ofReal_div, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_mul]
  apply dip_alg hn _ _ _ _ _ (Complex.ofReal_ne_zero.mpr hd.ne')
  exact_mod_cast twice_proj (coord b x) u

theorem free_ident (hn : 2 ≤ n) {b : Ball n} {x : Point n} (hx : x ∈ outside b)
    (u : Sph n) :
    free R b u.val x = traceKernel (A R b) (B R b) (coord b x) u + correction R b x := by
  rw [free, dip_ident R hn hx u]
  unfold traceKernel correction A B remainder
  rw [show pole R (rim b u.val) x = R.f (b.radius * euclidean (coord b x-u.val)) by
        rw [pole, delta_len],
      mono_alg R hn _ _ b.radius_pos (delta_pos hx u)]
  ring

theorem correction_lim (b : Ball n) (hb : n = 2 → R.f b.radius ≠ 0) (v : Sph n) :
    Tendsto (correction R b) (𝓝[outside b] (rim b v.val)) (𝓝 0) := by
  have he : correction R b (rim b v.val) = 0 := by
    rw [correction, centWt, pole, onrim, unitMode]
    by_cases ht : n = 2
    · rw [if_pos ht, if_pos ht, inv_mul_cancel₀ (hb ht), sub_self]
    · rw [if_neg ht, if_neg ht, zero_mul, sub_self]
  have hp : 0 < euclidean (rim b v.val-b.center) := by rw [onrim]; exact b.radius_pos
  have hc : ContinuousAt (correction R b) (rim b v.val) :=
    (continuousAt_const.mul (pole_smooth R hp).continuousAt).sub continuousAt_const
  rw [← he]
  exact hc.continuousWithinAt

end TraceAux
end Layer
end Physical
end Passive
end
