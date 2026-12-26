import Passive.SphereAngular

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}

namespace Spherical
open scoped Pointwise RealInnerProductSpace

attribute [local instance] compact

/-! # Two constant fluxes and exterior normalization -/

def fluxF (n : ℕ) (t z : ℝ) : ℝ := (1-t*z) * weight n (rad t z)
def fluxG (n : ℕ) (t z : ℝ) : ℝ := t^(n-1) * (t-z) * weight n (rad t z)

theorem derivWt (hn : 2 ≤ n) (t z : ℝ) (hp : 0 < rad t z) :
    HasDerivAt (fun s => weight n (rad s z))
      (-(n:ℝ)*(t-z) * weight n (rad t z) / rad t z) t := by
  have h := ((((hasDerivAt_id' t).const_mul 2).mul_const z).const_sub 1).add
    ((hasDerivAt_id' t).pow 2)
  apply (weight_deriv hn h hp).congr_deriv
  simp only [rad, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, ← div_div]
  ring

theorem derivF (hn : 2 ≤ n) (t z : ℝ) (hp : 0 < rad t z) :
    HasDerivAt (fun s => fluxF n s z) (ang n t z) t := by
  apply ((((hasDerivAt_id' t).mul_const z).const_sub 1).mul
    (derivWt hn t z hp)).congr_deriv
  unfold ang gradZ
  field_simp
  unfold rad
  ring

theorem derivG (hn : 2 ≤ n) (t z : ℝ) (hp : 0 < rad t z) :
    HasDerivAt (fun s => fluxG n s z) (-t^(n-2) * ang n t z) t := by
  have hi := hasDerivAt_id' t
  apply (((hi.pow (n-1)).mul (hi.sub_const z)).mul
    (derivWt hn t z hp)).congr_deriv
  have he : t^(n-1) = t^(n-2)*t := by rw [← pow_succ, show n-2+1 = n-1 by omega]
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one,
    show n-1-1 = n-2 by omega, he, ang, gradZ]
  field_simp
  unfold rad
  ring

theorem flux_const {f : ℝ → ℝ}
    (hf : ∀ t ∈ Ioo (-1:ℝ) 1, HasDerivAt f 0 t) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    f t = f 0 := by
  refine (convex_Ioo (-1:ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun s hs => (hf s hs).differentiableAt.differentiableWithinAt) ?_ ht (by simp)
  intro s hs
  rw [fderivWithin_of_isOpen isOpen_Ioo hs, (hf s hs).hasFDerivAt.fderiv]
  ext
  simp

theorem integralF (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (v : Sph n) :
    ∫ u : Sph n, fluxF n t (dot v.val u.val) ∂uniform n = 1 := by
  haveI := uniform_prob hn
  let F := fun p : ℝ × Point n => fluxF n p.1 (dot v.val p.2)
  have hd (s : ℝ) (hs : s ∈ Ioo (-1:ℝ) 1) :
      HasDerivAt (fun y => ∫ u : Sph n, F (y,u.val) ∂uniform n) 0 s := by
    apply (hasDeriv_sphere (μ := uniform n) (x := s) F
      (fun u => ang n s (dot v.val u.val)) ?_
      (fun u => derivF hn s _ (rad_pos hs v u))).congr_deriv
    · exact ang_integral hn hs v
    · intro u
      unfold F fluxF
      apply ContDiffAt.mul
      · unfold dot
        fun_prop
      · apply weight_smooth
        · unfold rad dot
          fun_prop
        · exact rad_pos hs v u
  exact (flux_const hd ht).trans (by simp [F, fluxF, weight, rad])

theorem integralG (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (v : Sph n) :
    ∫ u : Sph n, fluxG n t (dot v.val u.val) ∂uniform n = 0 := by
  haveI := uniform_prob hn
  let G := fun p : ℝ × Point n => fluxG n p.1 (dot v.val p.2)
  have hd (s : ℝ) (hs : s ∈ Ioo (-1:ℝ) 1) :
      HasDerivAt (fun y => ∫ u : Sph n, G (y,u.val) ∂uniform n) 0 s := by
    apply (hasDeriv_sphere (μ := uniform n) (x := s) G
      (fun u => -s^(n-2) * ang n s (dot v.val u.val)) ?_
      (fun u => derivG hn s _ (rad_pos hs v u))).congr_deriv
    · rw [integral_const_mul, ang_integral hn hs v, mul_zero]
    · intro u
      unfold G fluxG
      apply ContDiffAt.mul
      · unfold dot
        fun_prop
      · apply weight_smooth
        · unfold rad dot
          fun_prop
        · exact rad_pos hs v u
  exact (flux_const hd ht).trans (by simp [G, fluxG, zero_pow (show n-1 ≠ 0 by omega)])

theorem nonneg (x : Point n) : 0 ≤ euclidean x := Real.sqrt_nonneg _

theorem econt : Continuous (euclidean (n := n)) := by
  rw [← funext (norm_embed (n := n))]
  exact embed_continuous.norm

theorem sub_lower (x y : Point n) :
    |euclidean x - euclidean y| ≤ euclidean (x-y) := by
  simp only [← norm_embed]
  exact abs_norm_sub_norm_le _ _

theorem sub_upper (x y : Point n) :
    euclidean (x-y) ≤ euclidean x + euclidean y := by
  simp only [← norm_embed]
  exact norm_sub_le _ _

theorem dist_pos {x : Point n} (hx : 1 < euclidean x) (u : Sph n) :
    0 < euclidean (x-u.val) :=
  lt_of_lt_of_le (sub_pos.mpr (by rwa [sph_unit])) ((le_abs_self _).trans (sub_lower _ _))

theorem e_sub_sq (x : Point n) (u : Sph n) :
    euclidean (x-u.val)^2 = euclidean x ^ 2 - 2*dot x u.val + 1 := by
  rw [euclidean_sq, euclidean_sq, dot_sub, Runge.dot_comm x, dot_sub,
      Runge.dot_comm u.val (x-u.val), dot_sub, u.property, Runge.dot_comm u.val]
  ring

def direction (x : Point n) (hx : 1 < euclidean x) : Sph n :=
  ⟨(euclidean x)⁻¹ • x, by
    have hp : 0 < euclidean x := by linarith
    rw [Runge.dot_scale, ← euclidean_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hp.ne')]⟩

theorem rescale {x : Point n} (hx : 1 < euclidean x) (u : Sph n) :
    Real.sqrt (rad (euclidean x)⁻¹ (dot (direction x hx).val u.val)) =
      (euclidean x)⁻¹ * euclidean (x-u.val) := by
  have hp : 0 < euclidean x := by linarith
  have hd := dist_pos hx u
  suffices h : rad (euclidean x)⁻¹ (dot (direction x hx).val u.val) =
      ((euclidean x)⁻¹ * euclidean (x-u.val))^2 by
    rw [h, Real.sqrt_sq (by positivity)]
  unfold rad direction
  simp only [Runge.dot_smul, mul_pow, e_sub_sq]
  field_simp

end Spherical
end Physical
end Passive
end
