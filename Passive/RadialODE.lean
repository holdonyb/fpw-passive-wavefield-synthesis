import Passive.RadialRaw

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}

namespace RadialKernel

variable {a r t x y : ℝ} {m : ℕ}

lemma density_deriv (a k : ℝ) (m : ℕ) (t r : ℝ) :
    HasDerivAt (fun x => density a k m x t) (density a k (m+1) r t) r := by
  have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by
    simpa using (hasDerivAt_id' r).ofReal_comp
  convert (((hc.const_mul (rate k t)).cexp).mul_const ((t^a : ℝ) : ℂ)).mul_const
    (aux a k m t) using 1
  all_goals try rfl
  simp only [density, aux, pow_succ]
  ring

lemma laplace_hasDerivAt (ha : -1 < a) (hk : 0 < k) (m : ℕ) (hr : 0 < r) :
    HasDerivAt (laplace a k m) (laplace a k (m+1) r) r := by
  have hp := half_pos hr
  have hb : 0 ≤ a + ((m+1 : ℕ) : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (m+1)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := density a k m) (F' := density a k (m+1)) (Ioi_mem_nhds (half_lt_self hr))
    (.of_forall fun x => density_meas a k m x) (density_integrable ha hk hr m)
    (density_meas a k (m+1) r) ?_
    ((integrable_env ha hb hk.le hp).const_mul ((2*k)⁻¹)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact fun x hx => density_bound ha hk ht (m+1) (le_of_lt hx)
  · exact .of_forall fun t x _ => density_deriv a k m t x

lemma laplace_smooth (ha : -1 < a) (hk : 0 < k) (m : ℕ) :
    ContDiffOn ℝ ∞ (laplace a k m) (Ioi 0) := by
  have hd (j : ℕ) : DifferentiableOn ℝ (laplace a k j) (Ioi 0) :=
    fun x hx => (laplace_hasDerivAt ha hk j hx).differentiableAt.differentiableWithinAt
  rw [contDiffOn_infty]
  intro q
  induction q generalizing m with
  | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using (hd m).continuousOn
  | succ q ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨hd m, by simp, (ih (m+1)).congr ?_⟩
    exact fun x hx => (laplace_hasDerivAt ha hk m hx).deriv

lemma shift_pow_deriv (a k : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => shift k x ^ ((a : ℂ)+1))
      (((a : ℂ)+1)*shift k t^(a:ℂ)) t := by
  have hd : HasDerivAt (shift k) 1 t := by
    unfold shift
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp.sub_const (2*I*k)
  have hs := ((hasDerivAt_id' (shift k t)).cpow_const (c := (a:ℂ)+1)
    (shift_mem ht k)).comp t hd
  simpa [Function.comp_def] using hs

lemma shift_mem_of_k (hk : 0 < k) (x : ℝ) : shift k x ∈ Complex.slitPlane := by
  apply Or.inr
  rw [shift_im]
  exact neg_ne_zero.mpr (by positivity)

lemma boundary_cont (ha : -1 < a) (hk : 0 < k) (r : ℝ) :
    ContinuousAt (density (a+1) k 0 r) 0 := by
  unfold density aux
  refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) (ContinuousAt.mul ?_
    (ContinuousAt.cpow ?_ continuousAt_const (shift_mem_of_k hk 0)))
  · unfold rate
    fun_prop
  · exact Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_id.rpow_const (p := a+1) (.inr (by linarith)))
  · unfold rate
    fun_prop
  · unfold shift
    fun_prop

lemma rate_square (k t : ℝ) :
    rate k t ^ 2 + (k : ℂ)^2 = (t : ℂ) * shift k t := by
  unfold rate shift
  linear_combination (k:ℂ)^2 * Complex.I_sq

lemma boundary_deriv (a k r : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x => -density (a+1) k 0 r x)
      ((r : ℂ) * density a k 2 r t + (2*(a : ℂ)+2) * density a k 1 r t +
        (r : ℂ) * (k:ℂ)^2 * density a k 0 r t) t := by
  have hd : HasDerivAt (rate k) (-1) t := by
    unfold rate
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp.const_sub (I*k)
  have ht1 := ((hasDerivAt_id' t).rpow_const (p := a+1) (.inl ht.ne')).ofReal_comp
  have hp := (((hd.mul_const (r:ℂ)).cexp.mul ht1).mul (shift_pow_deriv a k ht)).neg
  simp only [density, aux, pow_zero, one_mul, pow_one, Complex.ofReal_add,
    Complex.ofReal_one]
  convert hp using 1
  all_goals try rfl
  · simp only [Pi.mul_apply, one_mul, add_sub_cancel_right, Real.rpow_add_one ht.ne',
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
      Complex.cpow_add _ _ (shift_nonzero ht k), Complex.cpow_one]
    have hq := rate_square k t
    unfold rate shift at *
    linear_combination (r:ℂ) * Complex.exp ((I*k-t)* r) * ((t ^ a : ℝ) : ℂ) *
      ((t - 2 * I*k : ℂ) ^ (a:ℂ)) * hq

lemma laplace_identity (ha : -1 < a) (hk : 0 < k) (hr : 0 < r) :
    (r:ℂ) * laplace a k 2 r + (2*(a:ℂ)+2) * laplace a k 1 r +
      (r:ℂ) * (k:ℂ)^2 * laplace a k 0 r = 0 := by
  let F := fun x => -density (a+1) k 0 r x
  let G := fun t => (r : ℂ) * density a k 2 r t + (2*(a : ℂ)+2) * density a k 1 r t +
        (r : ℂ) * (k:ℂ)^2 * density a k 0 r t
  have hD : ∀ x ∈ Ioi (0:ℝ), HasDerivAt F (G x) x :=
    fun _ hx => boundary_deriv a k r hx
  have hF : IntegrableOn F (Ioi 0) :=
    (density_integrable (by linarith : -1 < a+1) hk hr 0).neg
  have h₂ := (density_integrable ha hk hr 2).const_mul (r:ℂ)
  have h₁ := (density_integrable ha hk hr 1).const_mul (2*(a:ℂ)+2)
  have h₀ := (density_integrable ha hk hr 0).const_mul ((r:ℂ)*(k:ℂ)^2)
  have hG : IntegrableOn G (Ioi 0) := (h₂.add h₁).add h₀
  have htop := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hD hG hF
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (boundary_cont ha hk r).neg.continuousWithinAt hD hG htop
  dsimp [G, F] at h
  rw [integral_add (f := fun t => (r:ℂ) * density a k 2 r t +
        (2*(a:ℂ)+2)*density a k 1 r t) (h₂.add h₁) h₀, integral_add h₂ h₁, integral_const_mul,
      integral_const_mul, integral_const_mul] at h
  have hz : density (a+1) k 0 r 0 = 0 := by
    simp [density, Real.zero_rpow (by linarith : a+1 ≠ 0)]
  rw [hz, neg_zero, sub_zero] at h
  exact h

lemma lag_derivative {C : ℂ} (ha : -1 < a) (hk : 0 < k) (m : ℕ) (hr : 0 < r) :
    deriv (fun x => C * laplace a k m x) r = C * laplace a k (m+1) r :=
  ((laplace_hasDerivAt ha hk m hr).const_mul C).deriv

lemma lag_ode (ha : -1 < a) (hk : 0 < k) (C : ℂ) (hr : 0 < r) :
    deriv (deriv (fun x => C * laplace a k 0 x)) r +
    ((2*(a:ℂ)+2) / r) * deriv (fun x => C * laplace a k 0 x) r +
    (k:ℂ)^2 * (C * laplace a k 0 r) = 0 := by
  have he : deriv (fun x => C * laplace a k 0 x) =ᶠ[𝓝 r]
      (fun x => C * laplace a k 1 x) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact lag_derivative ha hk 0 hx
  rw [he.deriv_eq, lag_derivative ha hk 1 hr, lag_derivative ha hk 0 hr]
  norm_num
  have hp : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  linear_combination C * laplace_identity ha hk hr

end RadialKernel
end Physical
end Passive
end
