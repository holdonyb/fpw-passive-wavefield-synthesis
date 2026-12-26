import Passive.SingleField

/-! Spherical inversion in the coordinates of an individual ball. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open TraceAux

def scale (x : Point n) : ℝ := (euclidean x)⁻¹
def reflect (x : Point n) : Point n := (scale x)^2 • x

variable {x : Point n}

lemma scale_pos (hx : 1 < euclidean x) : 0 < scale x :=
  inv_pos.mpr (zero_lt_one.trans hx)

lemma scale_lt (hx : 1 < euclidean x) : scale x < 1 :=
  inv_lt_one_of_one_lt₀ hx

lemma reflect_len (hx : 1 < euclidean x) : euclidean (reflect x) = scale x := by
  have h := zero_lt_one.trans hx
  rw [reflect,escale,abs_of_nonneg (sq_nonneg _)]
  unfold scale
  field_simp

lemma reflect_dist (hx : 1 < euclidean x) (u : Sph n) :
    euclidean (reflect x-u.val) = scale x * euclidean (x-u.val) := by
  have h := zero_lt_one.trans hx
  have hp := scale_pos hx
  refine (sq_eq_sq₀ (Spherical.nonneg _) (mul_nonneg hp.le (Spherical.nonneg _))).mp ?_
  rw [Spherical.e_sub_sq,reflect_len hx,mul_pow,Spherical.e_sub_sq]
  unfold reflect scale
  rw [Runge.dot_smul]
  field_simp
  ring

lemma reflect_inside (b : Ball n) (hx : 1 < euclidean x) :
    rim b (reflect x) ∈ inner b := by
  change euclidean (b.center + b.radius • reflect x - b.center) < b.radius
  rw [add_sub_cancel_left,escale,abs_of_pos b.radius_pos,reflect_len hx]
  exact mul_lt_of_lt_one_right b.radius_pos (scale_lt hx)

lemma rim_outside (b : Ball n) (hx : 1 < euclidean x) :
    rim b x ∈ outside b := by
  change b.radius < euclidean (b.center + b.radius • x - b.center)
  rw [add_sub_cancel_left,escale,abs_of_pos b.radius_pos]
  exact lt_mul_of_one_lt_right b.radius_pos hx

lemma away_inner {b : Ball n} {y : Point n} (h : y ∈ inner b) : y ∈ away b := ne_of_lt h

abbrev spatial (v : Sph n) := 𝓝[{x | 1 < euclidean x}] v.val

lemma outside_event (v : Sph n) : ∀ᶠ x in spatial v, 1 < euclidean x := self_mem_nhdsWithin

lemma spatial_id (v : Sph n) : Tendsto id (spatial v) (𝓝 v.val) := nhdsWithin_le_nhds

lemma spatial_scale (v : Sph n) : Tendsto scale (spatial v) (𝓝 1) := by
  have h : Tendsto euclidean (spatial v) (𝓝 1) := by
    simpa [ue] using (econt.tendsto v.val).mono_left (nhdsWithin_le_nhds
      (s := {x : Point n | 1 < euclidean x}))
  simpa using! h.inv₀ one_ne_zero

lemma spatial_reflect (v : Sph n) : Tendsto reflect (spatial v) (𝓝 v.val) := by
  simpa using! ((spatial_scale v).pow 2).smul (spatial_id v)

lemma rim_cont (b : Ball n) : Continuous (rim b) := by unfold rim; fun_prop

lemma rim_lim (b : Ball n) (v : Sph n) :
    Tendsto (rim b) (spatial v) (𝓝 (rim b v.val)) :=
  ((rim_cont b).tendsto _).mono_left nhdsWithin_le_nhds

lemma reflect_lim (b : Ball n) (v : Sph n) :
    Tendsto (fun x => rim b (reflect x)) (spatial v) (𝓝 (rim b v.val)) :=
  ((rim_cont b).tendsto _).comp (spatial_reflect v)

lemma spatial_close (v : Sph n) :
    ∀ᶠ x in spatial v, 1 < euclidean x ∧ 1/2 ≤ scale x ∧
      ∀ u : Sph n, euclidean (x-u.val) ≤ 3 := by
  have h := (econt.tendsto v.val).mono_left
    (nhdsWithin_le_nhds (s := {x : Point n | 1 < euclidean x}))
  rw [ue] at h
  filter_upwards [outside_event v,(spatial_scale v).eventually
    (le_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),h.eventually
    (ge_mem_nhds (show (1:ℝ) < 2 by norm_num))] with x hx hh h2
  refine ⟨hx,hh,fun u => (Spherical.sub_upper _ _).trans ?_⟩
  rw [ue]
  linarith

lemma spatial_ne (v : Sph n) : (spatial v).NeBot := by
  let b : Ball n := ⟨0,1,zero_lt_one⟩
  letI := ext_ne b v
  exact (coord_lim b v).neBot

lemma rim_coord (b : Ball n) (x : Point n) : rim b (coord b x) = x := by
  rw [coord,rim,smul_inv_smul₀ b.radius_pos.ne',add_sub_cancel]
end Boundary
end Passive
end
