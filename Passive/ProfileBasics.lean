import Passive.PhysData
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}
namespace Beam
open Runge

/- Elementary geometry in the physical Euclidean metric. -/
variable {u v y x : Point n}

theorem spread_pos (hn : 2 ≤ n) : 0 < spread n := by
  have h : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  unfold spread
  linarith

theorem dot_add (u v y : Point n) : dot (u + v) y = dot u y + dot v y := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_sub (u v y : Point n) : dot (u - v) y = dot u y - dot v y := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

theorem dot_neg (u y : Point n) : dot (-u) y = -dot u y := by
  simp [dot, Finset.sum_neg_distrib]

theorem dot_zero (u : Point n) : dot 0 u = 0 := by simp [dot]

theorem dot_smul_right (s : ℝ) (u y : Point n) :
    dot u (s • y) = s * dot u y := by rw [dot_comm, dot_smul, dot_comm y]

theorem enonneg (y : Point n) : 0 ≤ euclidean y := Real.sqrt_nonneg _

theorem coor (y : Point n) (i : Fin n) : |y i| ≤ euclidean y := by
  have h := coord_le_dot y i
  rw [← euclidean_sq y] at h
  nlinarith [sq_abs (y i), enonneg y, abs_nonneg (y i)]

theorem norm_le (y : Point n) : ‖y‖ ≤ euclidean y := by
  apply (pi_norm_le_iff_of_nonneg (enonneg y)).mpr
  exact fun i => by simpa using coor y i

theorem epos (hy : y ≠ 0) : 0 < euclidean y :=
  (norm_pos_iff.mpr hy).trans_le (norm_le _)

theorem eunit (hy : dot y y = 1) : euclidean y = 1 := by
  simp [euclidean, hy]

theorem unit_ne (hy : dot y y = 1) : y ≠ 0 := by
  rintro rfl
  simp [dot] at hy

theorem escale {r : ℝ} (hr : 0 ≤ r) (y : Point n) :
    euclidean (r • y) = r * euclidean y := by
  rw [euclidean, dot_scale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr]
  rfl

theorem ray_scale {r : ℝ} (hr : 0 < r) (y : Point n) :
    ray (r • y) = ray y := by
  rw [ray, escale hr.le, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  rfl

theorem ray_unit (hy : 0 < euclidean y) : dot (ray y) (ray y) = 1 := by
  rw [ray, dot_scale, ← euclidean_sq y]
  field_simp

theorem ray_recover (hy : 0 < euclidean y) : euclidean y • ray y = y :=
  smul_inv_smul₀ hy.ne' y

theorem dot_cont : Continuous (fun p : Point n × Point n => dot p.1 p.2) := by
  unfold dot
  fun_prop

theorem econt : Continuous (euclidean (n := n)) := by
  unfold euclidean dot
  fun_prop

theorem ray_cont (hy : 0 < euclidean y) : ContinuousAt ray y :=
  (econt.continuousAt.inv₀ hy.ne').smul continuousAt_id

theorem line_null (hn : 2 ≤ n) (hv : dot v v = 1) :
    volume (↑(Submodule.span ℝ ({v} : Set (Point n))) : Set (Point n)) = 0 := by
  apply Measure.addHaar_submodule
  intro he
  have h := finrank_span_singleton (K := ℝ) (unit_ne hv)
  rw [he, finrank_top, Module.finrank_pi, Fintype.card_fin] at h
  omega

theorem perp_pos (hv : dot v v = 1)
    (hy : y ∉ Submodule.span ℝ ({v} : Set (Point n))) :
    (dot v y)^2 < (euclidean y)^2 := by
  have hp : y - dot v y • v ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => hy (Submodule.mem_span_singleton.mpr ⟨dot v y, h.symm⟩)
  have h : 0 < dot (y - dot v y • v) (y - dot v y • v) := by
    rw [← euclidean_sq]
    exact pow_pos (epos hp) _
  rw [dot_sub, dot_smul, dot_comm y, dot_sub, dot_smul, dot_comm v (y - _),
    dot_sub, dot_smul, hv, dot_comm y v] at h
  rw [euclidean_sq]
  nlinarith

theorem phase_pos (hv : dot v v = 1)
    (hy : y ∉ Submodule.span ℝ ({v} : Set (Point n))) :
    0 < euclidean y + dot v y := by
  nlinarith [perp_pos hv hy, enonneg y]

theorem unit_launch (k : ℝ) (v x : Point n) : ‖planeWave k v x‖ = 1 := by
  simp [planeWave, Complex.norm_exp]

theorem cis_unit (k t : ℝ) : ‖cis k t‖ = 1 := by
  simp [cis, Complex.norm_exp]

def weight (y : Point n) : ℝ := (euclidean y)⁻¹ ^ spread n
def wave (k : ℝ) (y x : Point n) : ℂ := (weight y : ℂ) * planeWave k (-ray y) x

theorem weight_pos (hy : 0 < euclidean y) : 0 < weight y :=
  Real.rpow_pos_of_pos (inv_pos.mpr hy) _

theorem wave_norm (k : ℝ) (y x : Point n) : ‖wave k y x‖ = weight y := by
  rw [wave, norm_mul, unit_launch, mul_one, Complex.norm_real, Real.norm_eq_abs,
    weight, abs_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (enonneg y)) _)]

theorem weight_cont (hy : 0 < euclidean y) : ContinuousAt weight y :=
  (econt.continuousAt.inv₀ hy.ne').rpow_const (Or.inl (inv_ne_zero hy.ne'))

theorem wave_cont (k : ℝ) (hy : 0 < euclidean y) (x : Point n) :
    ContinuousAt (fun p : Point n × Point n => wave k p.1 p.2) (y,x) := by
  have hr : ContinuousAt (fun p : Point n × Point n => ray p.1) (y,x) :=
    (ray_cont hy).comp_of_eq (x := (y,x)) continuousAt_fst rfl
  have hw : ContinuousAt (fun p : Point n × Point n => weight p.1) (y,x) :=
    (weight_cont hy).comp_of_eq (x := (y,x)) continuousAt_fst rfl
  unfold wave planeWave dot
  fun_prop

def band (n : ℕ) := {y : Point n | 1/2 ≤ euclidean y ∧ euclidean y ≤ 3/2}

theorem band_pos (hy : y ∈ band n) : 0 < euclidean y :=
  lt_of_lt_of_le (by norm_num) hy.1

theorem band_compact (n : ℕ) : IsCompact (band n) := by
  refine (isCompact_closedBall (0 : Point n) (3/2)).of_isClosed_subset
    ((isClosed_le continuous_const econt).inter (isClosed_le econt continuous_const)) ?_
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact (norm_le x).trans hx.2

theorem uniform_wave (k : ℝ) {K : Set (Point n)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ band n, ∀ y' ∈ band n, dist y y' < δ →
      ∀ x ∈ K, ‖wave k y x - wave k y' x‖ < ε := by
  have hc : ContinuousOn (fun p : Point n × Point n => wave k p.1 p.2)
      (band n ×ˢ K) := fun p hp =>
    (wave_cont k (band_pos hp.1) _).continuousWithinAt
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (((band_compact n).prod hK).uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨δ,hδ, ?_⟩
  intro y hy y' hy' hyy x hx
  rw [← dist_eq_norm]
  exact h (y,x) ⟨hy,hx⟩ (y',x) ⟨hy',hx⟩ (by
    rw [Prod.dist_eq, dist_self]
    exact max_lt hyy hδ)

structure Block (n : ℕ) where
  b : Point n
  h : ℝ
  hp : 0 < h

def Block.full (Q : Block n) : Set (Point n) :=
  Icc Q.b (fun i => Q.b i + Q.h)

def Block.Safe (Q : Block n) (d : Point n) : Prop :=
  Q.full ⊆ band n ∧ ∃ c : ℝ, 0 < c ∧ ∀ y ∈ Q.full, c ≤ euclidean y + dot d y

theorem Block.compact (Q : Block n) : IsCompact Q.full := isCompact_Icc

theorem Block.dist (Q : Block n) (hy : y ∈ Q.full) : dist y Q.b ≤ Q.h := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg Q.hp.le).mpr
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hy.1 i))]
  linarith [show y i ≤ Q.b i + Q.h from hy.2 i]

theorem exists_safe {a d : Point n} {K : Set (Point n)} {ε : ℝ}
    (hn : 2 ≤ n) (hd : dot d d = 1) (ha : dot a a = 1)
    (hK : IsCompact K) (hε : 0 < ε) (k : ℝ) :
    ∃ Q : Block n, Q.Safe d ∧
      ∀ y ∈ Q.full, ∀ x ∈ K, ‖wave k y x - planeWave k a x‖ < ε := by
  have he : euclidean (-a) = 1 := eunit (by simpa [dot] using ha)
  have hw : ∀ x, wave k (-a) x = planeWave k a x := by
    intro x
    simp [wave, weight, ray, he]
  obtain ⟨δ,hδ,h⟩ := uniform_wave k hK hε
  let U := ball (-a) δ ∩ {y : Point n | 1/2 < euclidean y ∧ euclidean y < 3/2}
  have openU : IsOpen U :=
    isOpen_ball.inter ((isOpen_lt continuous_const econt).inter
      (isOpen_lt econt continuous_const))
  have hU : -a ∈ U := ⟨mem_ball_self hδ, by rw [he]; norm_num, by rw [he]; norm_num⟩
  obtain ⟨b,hb,hb'⟩ : ∃ b ∈ U, b ∉ Submodule.span ℝ ({d} : Set (Point n)) := by
    by_contra! hsub
    have hpos := openU.measure_pos volume ⟨-a,hU⟩
    exact hpos.ne' (measure_mono_null (fun y hy => hsub y hy) (line_null hn hd))
  let c := (euclidean b + dot d b)/2
  have hp := phase_pos hd hb'
  have hc : 0 < c := half_pos hp
  have ho : IsOpen {y : Point n | c < euclidean y + dot d y} := by
    apply isOpen_lt continuous_const
    exact econt.add (by unfold dot; fun_prop)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    ((openU.inter ho).mem_nhds (show b ∈ U ∩ _ from ⟨hb,half_lt_self hp⟩))
  let Q : Block n := ⟨b,r/2,half_pos hr⟩
  have hs (y : Point n) (hy : y ∈ Q.full) :
      y ∈ U ∩ {z : Point n | c < euclidean z + dot d z} :=
    hsub (mem_ball.mpr ((Q.dist hy).trans_lt (half_lt_self hr)))
  have ht : Q.full ⊆ band n := fun y hy => ⟨(hs y hy).1.2.1.le, (hs y hy).1.2.2.le⟩
  refine ⟨Q, ⟨ht, c, hc, fun y hy => (hs y hy).2.le⟩, ?_⟩
  intro y hy x hx
  rw [← hw]
  exact h y (ht hy) (-a) ⟨hU.2.1.le,hU.2.2.le⟩ (mem_ball.mp (hs y hy).1.1) x hx

end Beam
end Physical
end Passive
end
