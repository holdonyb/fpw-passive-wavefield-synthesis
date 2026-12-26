import Passive.SphereFlux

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

def weak (x : Point n) (u : Sph n) : ℝ := (euclidean (x-u.val)^(n-2))⁻¹

theorem decompP (hn : 2 ≤ n) {x : Point n} (hx : 1 < euclidean x) (u : Sph n) :
    poisson x u =
      ((euclidean x)⁻¹)^(n-2) * fluxF n (euclidean x)⁻¹ (dot (direction x hx).val u.val) -
        fluxG n (euclidean x)⁻¹ (dot (direction x hx).val u.val) := by
  have hp : 0 < euclidean x := by linarith
  have hd := dist_pos hx u
  unfold poisson fluxF fluxG weight
  rw [rescale hx, ← euclidean_sq,
      show n-1 = (n-2)+1 by omega, pow_succ,
      mul_pow, inv_pow, inv_pow]
  have hr : euclidean x ^ n = euclidean x ^ (n-2) * euclidean x ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  rw [hr]
  simp only [inv_pow]
  field_simp
  ring

theorem decompW (hn : 2 ≤ n) {x : Point n} (hx : 1 < euclidean x) (u : Sph n) :
    weak x u =
      ((euclidean x)⁻¹)^(n-2) * fluxF n (euclidean x)⁻¹ (dot (direction x hx).val u.val) +
        fluxG n (euclidean x)⁻¹ (dot (direction x hx).val u.val) := by
  have hp : 0 < euclidean x := by linarith
  have hd := dist_pos hx u
  unfold weak fluxF fluxG weight
  rw [rescale hx, show n-1 = (n-2)+1 by omega, pow_succ,
      mul_pow, inv_pow, inv_pow]
  have hr : euclidean x ^ n = euclidean x ^ (n-2) * euclidean x ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have hδ : euclidean (x-u.val)^n =
      euclidean (x-u.val)^(n-2) * euclidean (x-u.val)^2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have hs : 0 < euclidean x ^ 2 - 2 * dot x u.val + 1 := by
    rw [← e_sub_sq]
    positivity
  rw [hr, hδ, e_sub_sq]
  unfold direction
  simp only [Runge.dot_smul]
  field_simp
  rw [eq_div_iff (by rw [mul_comm (dot x u.val)]; exact hs.ne')]
  ring

theorem inv_mem {x : Point n} (hx : 1 < euclidean x) :
    (euclidean x)⁻¹ ∈ Ioo (-1:ℝ) 1 :=
  ⟨lt_trans (by norm_num) (inv_pos.mpr (lt_trans zero_lt_one hx)), inv_lt_one_of_one_lt₀ hx⟩

theorem flux_integrable (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (v : Sph n) :
    Integrable (fun u : Sph n => t^(n-2) * fluxF n t (dot v.val u.val)) (uniform n) ∧
    Integrable (fun u : Sph n => fluxG n t (dot v.val u.val)) (uniform n) := by
  haveI := uniform_prob hn
  have hz := dot_cont v.val
  have hw := wt_cont ht v
  exact ⟨cint (continuous_const.mul
      ((continuous_const.sub (continuous_const.mul hz)).mul hw)),
    cint ((continuous_const.mul (continuous_const.sub hz)).mul hw)⟩

theorem massP (hn : 2 ≤ n) {x : Point n} (hx : 1 < euclidean x) :
    ∫ u, poisson x u ∂uniform n = ((euclidean x)⁻¹)^(n-2) := by
  obtain ⟨hF, hG⟩ := flux_integrable hn (inv_mem hx) (direction x hx)
  simp_rw [decompP hn hx]
  rw [integral_sub hF hG, integral_const_mul, integralF hn (inv_mem hx),
    integralG hn (inv_mem hx), mul_one, sub_zero]

theorem massW (hn : 2 ≤ n) {x : Point n} (hx : 1 < euclidean x) :
    ∫ u, weak x u ∂uniform n = ((euclidean x)⁻¹)^(n-2) := by
  obtain ⟨hF, hG⟩ := flux_integrable hn (inv_mem hx) (direction x hx)
  simp_rw [decompW hn hx]
  rw [integral_add hF hG, integral_const_mul, integralF hn (inv_mem hx),
    integralG hn (inv_mem hx), mul_one, add_zero]

theorem mass_le_one {x : Point n} (hx : 1 < euclidean x) :
    ((euclidean x)⁻¹)^(n-2) ≤ 1 :=
  pow_le_one₀ (inv_nonneg.mpr (lt_trans zero_lt_one hx).le) (inv_mem hx).2.le

theorem dist_cont (x : Point n) : Continuous (fun u : Sph n => euclidean (x-u.val)) :=
  econt.comp (continuous_const.sub continuous_subtype_val)

theorem poisson_cont {x : Point n} (hx : 1 < euclidean x) : Continuous (poisson x) :=
  continuous_const.div ((dist_cont x).pow _) (fun u => pow_ne_zero _ (dist_pos hx u).ne')

theorem weak_cont {x : Point n} (hx : 1 < euclidean x) : Continuous (weak x) :=
  ((dist_cont x).pow _).inv₀ (fun u => pow_ne_zero _ (dist_pos hx u).ne')

theorem weak_nonneg (x : Point n) (u : Sph n) : 0 ≤ weak x u :=
  inv_nonneg.mpr (pow_nonneg (nonneg _) _)

theorem poisson_nonneg {x : Point n} (hx : 1 < euclidean x) (u : Sph n) :
    0 ≤ poisson x u := by
  unfold poisson
  rw [← euclidean_sq]
  exact div_nonneg (by nlinarith) (pow_nonneg (dist_pos hx u).le _)

end Spherical
end Physical
end Passive
end
