import Passive.Minimum

/-! An interior comparison principle for an arbitrary filled compactum at low frequency. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Sharp
open Cavity
open Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open Conservation Conservation.Outer Closure
variable {a b r t : ℝ} {u v : Point n → ℂ} {x y : Point n} {m : ℕ} {K U : Set (Point n)}

lemma direction_diff (hu : ContDiff ℝ 2 u) (i : Fin n) :
    Differentiable ℝ (directionalDerivative i u) :=
  ((hu.fderiv_right (by norm_num : (1:ℕ∞ω) + 1 ≤ 2)).clm_apply
    (contDiff_const (c := Runge.unitAxis i))).differentiable (by norm_num)

lemma first_sub (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (i : Fin n) :
    directionalDerivative i (fun z => u z - v z) =
      fun z => directionalDerivative i u z - directionalDerivative i v z := by
  funext z
  rw [directionalDerivative, fderiv_fun_sub (hu z) (hv z)]
  rfl

lemma op_sub (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (k : ℝ) (x : Point n) :
    HelmholtzOperator k (fun z => u z - v z) x =
      HelmholtzOperator k u x - HelmholtzOperator k v x := by
  simp only [HelmholtzOperator,laplacian,secondDirectionalDerivative,
    first_sub (hu.differentiable (by norm_num)) (hv.differentiable (by norm_num)),
    first_sub (direction_diff hu _) (direction_diff hv _),Finset.sum_sub_distrib]
  ring

lemma thick_at (hK : IsCompact K) (hx : x ∈ filled K) (h : x ∉ K) : filled K ∈ 𝓝 x := by
  have hs : connectedComponentIn Kᶜ x ⊆ filled K := fun _ hy => (same_fill hy).mp hx
  exact mem_of_superset (hK.isClosed.isOpen_compl.connectedComponentIn.mem_nhds
    (mem_connectedComponentIn h)) hs

lemma margin {f : Point n → ℝ} (hK : IsCompact K) (hc : ContinuousOn f K)
    (h : ∀ x ∈ K, 0 < f x) : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · exact ⟨1,one_pos,fun _ hx => hx.elim⟩
  obtain ⟨x,hx,hm⟩ := hK.exists_isMinOn hne hc
  exact ⟨f x,h x hx,fun _ hy => hm.le hy⟩

/-- This maximum principle only uses interior points of the filled compactum.
A positive real part of one homogeneous solution suffices as a barrier. -/
lemma positive_inside (hn : 2 ≤ n) (hk : 0 < k) (hK : IsCompact K)
    (hq : ∀ x, Regular k v x) (hp : ∀ x ∈ filled K, 0 < (v x).re)
    (hu : ContDiff ℝ 2 u) (hu' : ∀ x ∈ filled K, (HelmholtzOperator k u x).re ≤ 0)
    (he : ∀ x ∈ K, 0 < (u x).re) :
    ∀ x ∈ filled K, 0 < (u x).re := by
  obtain ⟨c,hc,hb⟩ := margin (f := fun z => (u z).re) hK
    (Complex.continuous_re.comp hu.continuous).continuousOn he
  intro x hx
  by_contra! hm
  let g (z : Point n) := ((u z).re - c) / (v z).re
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun z => (hq z).smooth.continuousAt
  have hg : ContinuousOn g (filled K) := ContinuousOn.div
    (((Complex.continuous_re.comp hu.continuous).sub continuous_const).continuousOn)
    (Complex.continuous_re.comp hv).continuousOn (fun z hz => (hp z hz).ne')
  obtain ⟨y,hy,hs⟩ := (compact_filled hn hK).exists_isMinOn ⟨x,hx⟩ hg
  have hn' : g y < 0 := (hs.le hx).trans_lt
    (div_neg_of_neg_of_pos (sub_neg.mpr (hm.trans_lt hc)) (hp x hx))
  have hy' : y ∉ K := fun h => hn'.not_ge (div_nonneg (sub_nonneg.mpr (hb y h)) (hp _ hy).le)
  let q (z : Point n) := (g y : ℂ) * v z
  let w (z : Point n) := u z - q z
  have hq' (z : Point n) : Regular k q z := (hq z).mul _
  have h2 : ContDiff ℝ 2 q := contDiff_iff_contDiffAt.mpr fun z => twice (hq' z)
  have hreal (z : Point n) : (w z).re = (u z).re - g y * (v z).re := by
    simp [w,q,Complex.mul_re]
  have hw : (w y).re = c := by
    rw [hreal]
    unfold g
    rw [div_mul_cancel₀ _ (hp y hy).ne']
    ring
  have hl : IsLocalMin (fun z => (w z).re) y := by
    filter_upwards [thick_at hK hy hy'] with z hz
    change (w y).re ≤ (w z).re
    rw [hw,hreal,le_sub_comm]
    exact (le_div_iff₀ (hp z hz)).mp (hs.le hz)
  have hlp := minimum_lap (hu.sub h2) hl
  have hn0 : (HelmholtzOperator k w y).re ≤ 0 := by
    unfold w
    rw [op_sub hu h2,(hq' y).pde,sub_zero]
    exact hu' y hy
  rw [HelmholtzOperator,← Complex.ofReal_pow,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hw] at hn0
  exact (add_pos_of_nonneg_of_pos hlp (mul_pos (sq_pos_of_pos hk) hc)).not_ge hn0

lemma low_freq (hn : 2 ≤ n) (hk : 0 < k) (hK : IsCompact K)
    (hB : ∀ x ∈ filled K, euclidean x ≤ b)
    (hsmall : k * b < Real.pi / 2)
    (hu : ContDiff ℝ 2 u) (hu' : ∀ x ∈ filled K, (HelmholtzOperator k u x).re ≤ 0)
    (he : ∀ x ∈ K, 0 < (u x).re) :
    ∀ x ∈ filled K, 0 < (u x).re := by
  let d : Sph n := Interior.axis hn
  refine positive_inside hn hk hK (v := planeWave k d.val) ?_ ?_ hu hu' he
  · intro z
    exact ⟨(contDiff_infty.mpr (fun m => planeWave_contDiff_order m _ _)).contDiffAt,
      helmholtzEquation_planeWave _ _ d.property z (mem_univ _)⟩
  intro z hz
  have h : |k * dot d.val z| < Real.pi / 2 := by
    rw [abs_mul,abs_of_pos hk]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((cs _ _).trans ?_) hk.le) hsmall
    rw [ue,one_mul]
    exact hB z hz
  rw [planeWave, ← Complex.ofReal_mul, mul_comm, Complex.exp_ofReal_mul_I_re]
  exact Real.cos_pos_of_mem_Ioo (abs_lt.mp h)
end Sharp
end Passive
end
