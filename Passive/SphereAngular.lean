import Passive.SphereCalculus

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

/-! # Angular integration by parts from elementary reflections -/

def axis (v : Sph n) (i : Fin n) (h : ℝ) : Point n :=
  v.val + h • Runge.unitAxis i

theorem dot_axis (v : Sph n) (i : Fin n) (u : Point n) (h : ℝ) :
    dot (axis v i h) u = dot v.val u + h * u i := by
  rw [axis, dot_add, Runge.dot_smul, Runge.dot_unitAxis]

theorem dot_axis_self (v : Sph n) (i : Fin n) (h : ℝ) :
    dot (axis v i h) (axis v i h) = 1 + 2*h*v.val i + h^2 := by
  rw [dot_axis, Runge.dot_comm, dot_axis, v.property]
  simp [axis, Runge.unitAxis]
  ring

def coeff (w a z h : ℝ) : ℝ := (z + h*a)/(1 + 2*h*w + h^2)
def stepI (w a z h : ℝ) : ℝ := 2 * coeff w a z h * (w+h) - a
def stepZ (w a z h : ℝ) : ℝ := 2 * coeff w a z h * (1+h*w) - z

theorem refl_steps (v u : Sph n) (i : Fin n) (h : ℝ) :
    (reflect (axis v i h) u).val i = stepI (v.val i) (u.val i) (dot v.val u.val) h ∧
    dot v.val (reflect (axis v i h) u).val = stepZ (v.val i) (u.val i) (dot v.val u.val) h := by
  rw [reflect_coord, dot_reflect, dot_axis_self, dot_axis,
      Runge.dot_comm v.val (axis v i h), dot_axis, v.property]
  simp [stepI, stepZ, coeff, axis, Runge.unitAxis]

@[simp] theorem stepI_zero (w a z : ℝ) : stepI w a z 0 = 2*z*w - a := by
  simp [stepI, coeff]

@[simp] theorem stepZ_zero (w a z : ℝ) : stepZ w a z 0 = z := by
  simp [stepZ, coeff]
  ring

theorem coeff_deriv (w a z : ℝ) : HasDerivAt (coeff w a z) (a - 2*w*z) 0 := by
  have id := hasDerivAt_id' (0:ℝ)
  convert! ((id.mul_const a).const_add z).div
    ((((id.const_mul 2).mul_const w).const_add 1).add (id.pow 2)) (by norm_num) using 1
  norm_num
  ring

theorem stepI_deriv (w a z : ℝ) :
    HasDerivAt (stepI w a z) (2*((a - 2*w*z)*w + z)) 0 := by
  have h := (((coeff_deriv w a z).const_mul 2).mul ((hasDerivAt_id' 0).const_add w)).sub_const a
  apply h.congr_deriv
  simp [coeff]
  ring

theorem stepZ_deriv (w a z : ℝ) :
    HasDerivAt (stepZ w a z) (2*(a - w*z)) 0 := by
  have h := (((coeff_deriv w a z).const_mul 2).mul
    (((hasDerivAt_id' 0).mul_const w).const_add 1)).sub_const z
  apply h.congr_deriv
  simp [coeff]
  ring

def testAng (n : ℕ) (t w a z h : ℝ) : ℝ :=
  stepI w a z h * weight n (rad t (stepZ w a z h))

def gradZ (n : ℕ) (t z : ℝ) : ℝ :=
  n * t * weight n (rad t z) / rad t z

def testAngD (n : ℕ) (t w a z : ℝ) : ℝ :=
  2*((a - 2*w*z)*w + z)*weight n (rad t z) +
    (2*z*w-a) * (2*(a-w*z)*gradZ n t z)

theorem testAng_deriv (hn : 2 ≤ n) (t w a z : ℝ) (hp : 0 < rad t z) :
    HasDerivAt (testAng n t w a z) (testAngD n t w a z) 0 := by
  have hq := (((stepZ_deriv w a z).const_mul (2*t)).const_sub 1).add_const (t^2)
  have h := (stepI_deriv w a z).mul (weight_deriv hn hq (by simpa [rad] using hp))
  apply h.congr_deriv
  simp only [stepI_zero, stepZ_zero, testAngD, gradZ, rad, ← div_div]
  ring

def curve (t : ℝ) (v : Sph n) (i : Fin n) (p : ℝ × Point n) : ℝ :=
  testAng n t (v.val i) (p.2 i) (dot v.val p.2) p.1

theorem curve_smooth {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (v u : Sph n) (i : Fin n) :
    ContDiffAt ℝ 1 (curve t v i) (0,u.val) := by
  unfold curve testAng
  apply ContDiffAt.mul
  · unfold stepI coeff dot
    fun_prop (disch := norm_num)
  · apply weight_smooth
    · unfold rad stepZ coeff dot
      fun_prop (disch := norm_num)
    · simpa using rad_pos ht v u

theorem testAng_integral (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1)
    (v : Sph n) (i : Fin n) :
    ∫ u : Sph n, testAngD n t (v.val i) (u.val i) (dot v.val u.val) ∂uniform n = 0 := by
  haveI := uniform_prob hn
  let f := fun u : Sph n => u.val i * weight n (rad t (dot v.val u.val))
  have cf : Continuous f := (coord_cont _).mul (wt_cont ht v)
  have eq (h : ℝ) (u : Sph n) : curve t v i (h,u.val) = f (reflect (axis v i h) u) := by
    unfold curve testAng f
    rw [(refl_steps v u i h).1, (refl_steps v u i h).2]
  have hd := hasDeriv_sphere (μ := uniform n) (x := 0) (curve t v i)
    (fun u => testAngD n t (v.val i) (u.val i) (dot v.val u.val))
    (fun u => curve_smooth ht v u i)
    (fun u => testAng_deriv hn _ _ _ _ (rad_pos ht v u))
  have heq : (fun h => ∫ u : Sph n, curve t v i (h,u.val) ∂uniform n) =
      fun _ => ∫ u : Sph n, f u ∂uniform n := by
    funext h
    simp_rw [eq]
    exact integral_reflect _ cf
  rw [heq] at hd
  exact hd.unique (hasDerivAt_const _ _)

def ang (n : ℕ) (t z : ℝ) : ℝ :=
  ((n : ℝ)-1) * z * weight n (rad t z) - (1-z^2) * gradZ n t z

theorem sum_ang (v u : Sph n) (t : ℝ) :
    ∑ i, testAngD n t (v.val i) (u.val i) (dot v.val u.val) = 2 * ang n t (dot v.val u.val) := by
  let z := dot v.val u.val
  calc
    _ = ∑ i, (2 * weight n (rad t z) *
          (v.val i * u.val i - 2*z * (v.val i * v.val i) + z) +
        2 * gradZ n t z * (3*z * (v.val i * u.val i) -
          2*z^2 * (v.val i * v.val i) - u.val i * u.val i)) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold testAngD z
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hv : ∑ i, v.val i * v.val i = 1 := v.property
      have hu : ∑ i, u.val i * u.val i = 1 := u.property
      have hz : ∑ i, v.val i * u.val i = z := rfl
      rw [hv, hu, hz]
      unfold ang z
      ring

theorem testAng_cont {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (v : Sph n) (i : Fin n) :
    Continuous (fun u : Sph n => testAngD n t (v.val i) (u.val i) (dot v.val u.val)) := by
  have ha := coord_cont (n := n) i
  have hz := dot_cont v.val
  have hw := wt_cont ht v
  have hg : Continuous (fun u : Sph n => gradZ n t (dot v.val u.val)) :=
    (continuous_const.mul hw).div
      ((continuous_const.sub (continuous_const.mul hz)).add continuous_const)
      (fun u => (rad_pos ht v u).ne')
  exact ((continuous_const.mul (((ha.sub (continuous_const.mul hz)).mul
    continuous_const).add hz)).mul hw).add
      ((((continuous_const.mul hz).mul continuous_const).sub ha).mul
        ((continuous_const.mul (ha.sub (continuous_const.mul hz))).mul hg))

theorem ang_integral (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (v : Sph n) :
    ∫ u : Sph n, ang n t (dot v.val u.val) ∂uniform n = 0 := by
  haveI := uniform_prob hn
  apply (mul_eq_zero.mp (show (2 : ℝ) * _ = 0 from ?_)).resolve_left (by norm_num)
  rw [← integral_const_mul]
  simp_rw [← sum_ang v _ t]
  rw [integral_finsetSum _ (fun i _ => cint (testAng_cont ht v i))]
  simp_rw [testAng_integral hn ht v, Finset.sum_const_zero]

end Spherical
end Physical
end Passive
end
