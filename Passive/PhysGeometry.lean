import Passive.PhysData

/-! Euclidean geometry, the radiation scale and the differential of distance. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

theorem dotPlus (x y z : Point n) : dot (x+y) z = dot x z + dot y z := by
  simp [dot,add_mul,Finset.sum_add_distrib]

theorem dotMinus (x y z : Point n) : dot (x-y) z = dot x z - dot y z := by
  simp [dot,sub_mul,Finset.sum_sub_distrib]

theorem dotSum (x y z : Point n) : dot x (y+z) = dot x y + dot x z := by
  simp [dot,mul_add,Finset.sum_add_distrib]

theorem dotDiff (x y z : Point n) : dot x (y-z) = dot x y - dot x z := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]

theorem dotScale (x y : Point n) (r : ℝ) : dot x (r • y) = r * dot x y := by
  rw [Runge.dot_comm,Runge.dot_smul,Runge.dot_comm y]

theorem dotCont : Continuous (fun p : Point n × Point n => dot p.1 p.2) := by
  unfold dot
  fun_prop

theorem econt : Continuous (euclidean : Point n → ℝ) :=
  (dotCont.comp (continuous_id.prodMk continuous_id)).sqrt

theorem enn (x : Point n) : 0 ≤ euclidean x := Real.sqrt_nonneg _

theorem norm_le_e (x : Point n) : ‖x‖ ≤ euclidean x := by
  apply (pi_norm_le_iff_of_nonneg (enn x)).mpr
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Runge.coord_le_dot x i)

theorem ezero : euclidean (0 : Point n) = 0 := by simp [euclidean,dot]

theorem epos {x : Point n} (hx : x ≠ 0) : 0 < euclidean x :=
  (norm_pos_iff.mpr hx).trans_le (norm_le_e x)

theorem eneg (x : Point n) : euclidean (-x) = euclidean x := by simp [euclidean,dot]

theorem ecomm (x y : Point n) : euclidean (x-y) = euclidean (y-x) := by
  rw [← eneg,neg_sub]

theorem escale (r : ℝ) (x : Point n) : euclidean (r • x) = |r| * euclidean x := by
  unfold euclidean
  rw [Runge.dot_scale, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem cs (x y : Point n) : |dot x y| ≤ euclidean x * euclidean y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hl : dot x y ^ 2 ≤ dot x x * dot y y := by simpa [dot,sq] using h
  rw [← euclidean_sq,← euclidean_sq,← mul_pow] at hl
  exact le_of_sq_le_sq (by simpa [sq_abs]) (mul_nonneg (enn _) (enn _))

theorem etri (x y : Point n) : euclidean (x+y) ≤ euclidean x + euclidean y := by
  apply le_of_sq_le_sq _ (add_nonneg (enn _) (enn _))
  rw [euclidean_sq,dotPlus,dotSum,dotSum,Runge.dot_comm y x,← euclidean_sq,← euclidean_sq]
  nlinarith [le_trans (le_abs_self _) (cs x y)]

theorem etris (x y z : Point n) :
    euclidean (x-z) ≤ euclidean (x-y) + euclidean (y-z) := by
  simpa using etri (x-y) (y-z)

theorem ediff (x y : Point n) : |euclidean (x-y) - euclidean x| ≤ euclidean y := by
  rw [abs_sub_le_iff]
  constructor
  · have h := etri x (-y)
    rw [eneg,← sub_eq_add_neg] at h
    linarith
  · have h := etri (x-y) y
    rw [sub_add_cancel] at h
    linarith

theorem elower (x y : Point n) : euclidean x - euclidean y ≤ euclidean (x-y) := by
  linarith [(abs_le.mp (ediff x y)).1]

def region (n : ℕ) (B : ℝ) := {x : Point n | euclidean x ≤ B}

theorem regcompact (n : ℕ) (B : ℝ) : IsCompact (region n B) := by
  apply (isCompact_closedBall (0 : Point n) B).of_isClosed_subset
    (isClosed_le econt continuous_const)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact (norm_le_e x).trans hx

theorem ebound {K : Set (Point n)} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ K, euclidean x ≤ B := by
  obtain ⟨b,hb⟩ := hK.bddAbove_image econt.continuousOn
  exact ⟨max 1 b,zero_lt_one.trans_le (le_max_left _ _),fun x hx =>
    (hb (mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩

theorem ue (u : Sph n) : euclidean u.val = 1 := by
  rw [euclidean,u.property,Real.sqrt_one]

scoped instance sphcompact (n : ℕ) : CompactSpace (Sph n) := by
  apply (isCompact_iff_compactSpace (s := {x : Point n | dot x x = 1})).mp
  apply (regcompact n 1).of_isClosed_subset
    (isClosed_eq (dotCont.comp (continuous_id.prodMk continuous_id)) continuous_const)
  exact fun x hx => (ue ⟨x,hx⟩).le

theorem rayDot {x : Point n} (hx : 0 < euclidean x) : dot (ray x) (ray x) = 1 := by
  rw [ray,Runge.dot_scale,← euclidean_sq, inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hx.ne')]

theorem rayLen {x : Point n} (hx : 0 < euclidean x) : euclidean (ray x) = 1 :=
  ue ⟨ray x,rayDot hx⟩

theorem rayMul {x : Point n} (hx : 0 < euclidean x) : euclidean x • ray x = x := by
  rw [ray, smul_inv_smul₀ hx.ne']

theorem rayEval (x y : Point n) : dot (ray x) y = dot x y / euclidean x := by
  rw [ray,Runge.dot_smul,div_eq_inv_mul]

theorem spreadPos (hn : 2 ≤ n) : 0 < spread n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold spread
  linarith

theorem cisNorm (k r : ℝ) : ‖cis k r‖ = 1 := by
  simp [cis, Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem cisZero (k : ℝ) : cis k 0 = 1 := by simp [cis]

theorem cisAdd (k r s : ℝ) : cis k (r+s) = cis k r * cis k s := by
  simp only [cis,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem cisNeg (k r : ℝ) : cis (-k) r = cis k (-r) := by
  simp [cis]

theorem cisCancel (k r : ℝ) : cis k r * cis (-k) r = 1 := by
  rw [cisNeg,← cisAdd,add_neg_cancel,cisZero]

theorem cisCont (k : ℝ) : Continuous (cis k) := by unfold cis; fun_prop

theorem planeCis (k : ℝ) (d x : Point n) : planeWave k d x = cis k (dot d x) := by
  simp only [planeWave,cis,mul_assoc]

theorem planeNorm (k : ℝ) (d x : Point n) : ‖planeWave k d x‖ = 1 := by
  rw [planeCis,cisNorm]

theorem scaleNorm (k r : ℝ) (hr : 0 ≤ r) :
    ‖outgoingScale n k r‖ = r ^ spread n := by
  simp [outgoingScale, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hr (spread n)),cisNorm]

theorem eSmooth {x : Point n} (hx : 0 < euclidean x) : ContDiffAt ℝ ∞ euclidean x := by
  have hq : ContDiff ℝ ∞ (fun y : Point n => dot y y) := by unfold dot; fun_prop
  exact hq.contDiffAt.sqrt (by simpa only [← euclidean_sq] using pow_ne_zero 2 hx.ne')

def eform (x : Point n) : Point n →L[ℝ] ℝ :=
  ∑ i, x i • ContinuousLinearMap.proj i

theorem eform_apply (x y : Point n) : eform x y = dot x y := by
  simp [eform,dot]

theorem eDeriv {x : Point n} (hx : 0 < euclidean x) :
    HasFDerivAt euclidean (eform (ray x)) x := by
  have hq : HasFDerivAt (fun y : Point n => dot y y) (eform x + eform x) x := by
    unfold dot eform
    rw [← Finset.sum_add_distrib]
    exact HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i x).fun_mul (hasFDerivAt_apply i x)
  have hs := hq.sqrt (by simpa only [← euclidean_sq] using pow_ne_zero 2 hx.ne')
  suffices h : eform (ray x) = (1 / (2 * euclidean x)) • (eform x + eform x) by
    rw [h]
    exact hs
  ext y
  simp only [smul_apply,add_apply,eform_apply,rayEval,
    smul_eq_mul]
  ring

theorem radiusDeriv (z : Point n) {x : Point n} (hx : 0 < euclidean (x-z)) :
    HasFDerivAt (fun y => euclidean (y-z)) (eform (ray (x-z))) x := by
  exact (eDeriv hx).comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z)

end Layer
end Physical
end Passive
end
