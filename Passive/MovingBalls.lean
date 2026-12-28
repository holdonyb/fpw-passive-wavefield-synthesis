import Passive.MovingOrigin

/-! Covariance of the exact exterior response under translations. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Move
open Physical Physical.Layer
open Cavity
variable {n : ℕ} {k : ℝ}

variable {A : Rig n} {B H : ℝ} {x : Point n}

def shift (A : Rig n) (z : Point n) : Rig n where
  J := A.J
  inst := A.inst
  b i := ⟨z + (A.b i).center,(A.b i).radius,(A.b i).radius_pos⟩
  apart i j h := by simpa only [add_sub_add_left_eq_sub] using A.apart i j h

lemma shift_zone (z : Point n) : x ∈ (shift A z).zone ↔ x-z ∈ A.zone := by
  simp only [Rig.zone,shift,outside,mem_setOf_eq,sub_add_eq_sub_sub]

lemma shift_rim (z : Point n) (i : A.J) (u : Sph n) :
    rim ((shift A z).b i) u.val = z + rim (A.b i) u.val := by
  simp only [shift,rim,add_assoc]

lemma shift_remote {z : Point n} (h : A.Remote (B+H)) (hz : euclidean z ≤ H) :
    (shift A z).Remote B := by
  intro i
  change B + (A.b i).radius < euclidean (z + (A.b i).center)
  rw [add_comm z,← sub_neg_eq_add _ z]
  apply lt_of_lt_of_le _ (elower _ _)
  rw [eneg]
  linarith [h i]

lemma shift_inside {z : Point n} (h : A.Enclosed B) (hz : euclidean z ≤ H) :
    (shift A z).Enclosed (B+H) := by
  intro i
  change euclidean (z + (A.b i).center) + (A.b i).radius ≤ B+H
  linarith [h i,etri z (A.b i).center]

lemma wave_sum (k : ℝ) (d x y : Point n) :
    planeWave k d (x+y) = planeWave k d x * planeWave k d y := by
  rw [planeCis,dotSum,cisAdd,planeCis,planeCis]

lemma shift_input (A : Rig n) (k : ℝ) (d z : Point n) :
    (shift A z).input k d = (planeWave k d z) • A.input k d := by
  funext i
  ext u
  change -planeWave k d (rim ((shift A z).b i) u.val) =
    planeWave k d z * -planeWave k d (rim (A.b i) u.val)
  rw [shift_rim,wave_sum,mul_neg]

variable (hn : 2 ≤ n) (hk : 0 < k)
include hn hk

theorem shift_response (z : Point n) (g : A.Input) (hx : x ∈ (shift A z).zone) :
    (lift (shift A z) hn hk g).f x = (lift A hn hk g).f (x-z) := by
  let U := lift A hn hk g
  have ht (i : A.J) (v : Sph n) :
      Tendsto (fun y => y-z) (𝓝[(shift A z).zone] (rim ((shift A z).b i) v.val))
        (𝓝[A.zone] (rim (A.b i) v.val)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [id_eq,shift_rim,add_sub_cancel_left] using
        ((tendsto_id (x := 𝓝 (rim ((shift A z).b i) v.val))).sub_const z).mono_left
          (nhdsWithin_le_nhds (s := (shift A z).zone))
    filter_upwards [self_mem_nhdsWithin] with y hy using (shift_zone z).mp hy
  let V : Beam (shift A z) k :=
    ⟨fun y => U.f (y-z),U.edge,fun y h => reg_shift z (U.smooth _ ((shift_zone z).mp h)),
      fun i v => (U.trace i v).comp (ht i v),radiation_shift hn hk (lift_fast A hn hk g) U.out z⟩
  exact lift_eq (shift A z) hn hk V (lift_edge A hn hk g) hx

theorem shift_incident (z d : Point n) (hx : x ∈ (shift A z).zone) :
    (lift (shift A z) hn hk ((shift A z).input k d)).f x =
      planeWave k d z * (lift A hn hk (A.input k d)).f (x-z) := by
  rw [shift_input,shift_response hn hk _ _ hx]
  exact map_smul (evaluate A hn hk ⟨x-z,(shift_zone z).mp hx⟩) _ _
end Move
end Passive
end
