import Passive.GreenAnnulus

/-! Spherical test mass and extraction of the point value by shrinking the inner shell. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n m : ℕ} {k : ℝ} {d : Point n} {K : Set (Point n)}

open Energy Closure
variable {a b r : ℝ} {x y : Point n} {u v : Point n → ℂ} {c : Configuration n}

def pin (r : ℝ) (z : Point n) : ℝ :=
  -slope r (2*r) z / euclidean z^(n-2)

lemma pin_off (hr : 0 < r) (hx : x ∉ shell n r (2*r)) :
    pin r x = 0 := by
  simp [pin,slope_vanishes hr (by linarith : r < 2*r) hx]

lemma pin_nonneg (hr : 0 < r) (x : Point n) : 0 ≤ pin r x :=
  div_nonneg (neg_nonneg.mpr (slope_nonpositive hr (by linarith) x)) (pow_nonneg (enn x) _)

lemma pin_cont (n : ℕ) (hr : 0 < r) : Continuous (pin r : Point n → ℝ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ shell n r (2*r)
  · have hf := hr.trans_le hz.1
    exact (slope_cont n r (2*r)).continuousAt.neg.div (econt.continuousAt.pow _)
      (pow_ne_zero _ hf.ne')
  apply (continuousAt_const (y := (0 : ℝ))).congr
  filter_upwards [(shell_compact n r (2*r)).isClosed.isOpen_compl.mem_nhds hz] with w hw
  exact (pin_off hr hw).symm

lemma pin_int (n : ℕ) (hr : 0 < r) : Integrable (pin r : Point n → ℝ) :=
  (pin_cont n hr).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (shell_compact n r (2*r)) fun _ hx => pin_off hr hx)

def mass (n : ℕ) := ∫ z : Point n, pin 1 z

lemma mass_positive (hn : 2 ≤ n) : 0 < mass n := by
  obtain ⟨z,hz,hp,hd⟩ := profile_changes hn zero_lt_one (by norm_num : (1:ℝ) < 2*1)
  have h := (zero_lt_one.trans_le hz.1).ne'
  refine integral_pos_of_integrable_nonneg_nonzero (pin_cont n zero_lt_one)
    (pin_int n zero_lt_one) (pin_nonneg zero_lt_one) (x := z) ?_
  exact div_ne_zero (neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) hp.ne') hd.ne)) (pow_ne_zero _ h)

lemma profile_scale (hr : 0 < r) (t : ℝ) :
    profile r (2*r) (r^2*t) = profile 1 (2*1) t := by
  unfold profile
  congr 1
  field_simp

lemma profile_deriv_scale (hr : 0 < r) (t : ℝ) :
    deriv (profile r (2*r)) (r^2*t) * r^2 = deriv (profile 1 (2*1)) t := by
  have h : HasDerivAt (fun t => r^2*t) (r^2) t := by
    simpa using (hasDerivAt_id' t).const_mul (r^2)
  have hd := (((profile_c2 r (2*r)).differentiable (by norm_num) (r^2*t)).hasDerivAt).comp t h
  rw [show (profile r (2*r) ∘ fun t => r^2*t) = profile 1 (2*1) from
    funext (profile_scale hr)] at hd
  exact hd.deriv.symm

lemma pin_scaling (hn : 2 ≤ n) (hr : 0 < r) (x : Point n) :
    r^n * pin r (r • x) = pin 1 x := by
  have ht : dot (r • x) (r • x) = r^2 * dot x x := by
    rw [dotScale,Runge.dot_smul]
    ring
  rw [pin,pin,slope,slope,cutoff,cutoff,ht,profile_scale hr,escale,abs_of_pos hr,
    mul_pow,show r^n = r^2*r^(n-2) by rw [← pow_add,Nat.add_sub_of_le hn],
    ← profile_deriv_scale hr]
  rw [← mul_div_assoc, ← div_div_eq_mul_div]
  field_simp

lemma pin_mass (hn : 2 ≤ n) (hr : 0 < r) (y : Point n) :
    (∫ z, pin r (z-y)) = mass n := by
  rw [integral_sub_right_eq_self]
  have hi := Measure.integral_comp_smul_of_nonneg (volume : Measure (Point n)) (pin r) r
    (hR := hr.le)
  have hf : Module.finrank ℝ (Point n) = n := by
    change Module.finrank ℝ (Fin n → ℝ) = _
    rw [Module.finrank_pi,Fintype.card_fin]
  rw [hf,smul_eq_mul] at hi
  calc
    _ = r^n * ∫ z : Point n, pin r (r • z) := by
      rw [hi,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]
    _ = _ := by rw [← integral_const_mul];simp only [pin_scaling hn hr,mass]

def germPair (u v : Point n → ℂ) (y z : Point n) : ℂ :=
  (euclidean (z-y) : ℂ)^(n-2) * (v z * D (z-y) u z - u z * D (z-y) v z)

lemma shell_factor (hr : 0 < r) (y x : Point n) (u v : Point n → ℂ) :
    atFlux r (2*r) y u v x = - (pin r (x-y) : ℂ) * germPair u v y x := by
  by_cases hx : x-y ∈ shell n r (2*r)
  · have h := hr.trans_le hx.1
    have hh : (euclidean (x-y) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
    rw [atFlux,pin,germPair]
    push_cast
    field_simp
  · rw [atFlux_off hr (by linarith) u v hx,pin_off hr hx]
    simp

theorem contact (hn : 2 ≤ n) {z : ℂ}
    (hd : Tendsto (germPair u v y) (𝓝[≠] y) (𝓝 (u y)))
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, Integrable (atFlux r (2*r) y u v) ∧
      z + (∫ x, atFlux r (2*r) y u v x) = 0) :
    z = mass n * u y := by
  have hm := mass_positive hn
  by_contra ne
  let ε := ‖(mass n : ℂ) * u y - z‖ / (2*mass n)
  have hd0 : 0 < ‖(mass n : ℂ) * u y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ne))
  have he : 0 < ε := div_pos hd0 (by positivity)
  obtain ⟨δ,hδ,hclose⟩ := Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hd ε he)
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hq : ∀ᶠ s : ℝ in 𝓝[>] 0, s < δ/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hδ))
  obtain ⟨s,⟨hi,hz⟩,hs,hsmall⟩ := (h.and (hp.and hq)).exists
  change 0 < s at hs
  change s < δ/2 at hsmall
  let w (x : Point n) := pin s (x-y)
  have hw : Integrable w := (pin_int n hs).comp_sub_right y
  have hv : Integrable (fun x => (w x : ℂ) * u y) := (hw.ofReal).mul_const _
  have heq : (∫ x, (w x : ℂ) * u y + atFlux s (2*s) y u v x) =
      (mass n : ℂ) * u y - z := by
    rw [integral_add hv hi,integral_mul_const,show (∫ x, (w x : ℂ)) = ((∫ x, w x) : ℝ) from
      integral_ofReal (𝕜 := ℂ) (f := w)]
    rw [show (∫ x, w x) = mass n from pin_mass hn hs y,eq_neg_of_add_eq_zero_right hz]
    ring
  have hb : ∀ x, ‖(w x : ℂ) * u y + atFlux s (2*s) y u v x‖ ≤ w x * ε := by
    intro x
    rw [shell_factor hs,neg_mul]
    change ‖(w x : ℂ) * u y + -((w x : ℂ) * germPair u v y x)‖ ≤ _
    rw [← sub_eq_add_neg,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (pin_nonneg hs _),norm_sub_rev,← dist_eq_norm]
    by_cases hx : x-y ∈ shell n s (2*s)
    · apply mul_le_mul_of_nonneg_left _ (pin_nonneg hs _)
      have hm : x ≠ y := by
        intro hh
        have ha := hx.1
        rw [hh,sub_self,ezero] at ha
        linarith
      exact le_of_lt (hclose (a := x) ⟨Metric.mem_ball.mpr
        (by rw [dist_eq_norm];exact (norm_le_e _).trans_lt (by linarith [hx.2])),hm⟩)
    · simp [w,pin_off hs hx]
  have hle := norm_integral_le_of_norm_le (hw.mul_const ε) (ae_of_all _ hb)
  rw [heq,integral_mul_const,show (∫ x, w x) = mass n from pin_mass hn hs y] at hle
  dsimp [ε] at hle
  field_simp at hle
  linarith

end Conservation
end Passive
end
