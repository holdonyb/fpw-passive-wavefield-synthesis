import Passive.SoloTrial

/-! Uniform cost at a fixed radius from translation of the exact single-ball response. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Size
open Physical Physical.Layer
open Cavity Conservation Conservation.Outer Boundary Sharp Closure Equal
variable {n : ℕ} {k : ℝ}
variable {a M C : ℝ} {p : Ball n} {x : Point n}

def refBall (n : ℕ) (ha : 0 < a) : Ball n := ⟨0,a,ha⟩

lemma ref_shift (ha : 0 < a) (hp : p.radius = a) :
    Move.shift (singleBall (refBall n ha)) p.center = singleBall p := by
  subst a
  cases p
  simp [refBall,Move.shift,singleBall]

lemma solo_shift (hn : 2 ≤ n) (hk : 0 < k) (ha : 0 < a)
    (hp : p.radius = a) (hx : a < euclidean (x-p.center)) (φ : Density n) :
    (solo hn hk p φ).f x = (solo hn hk (refBall n ha) φ).f (x-p.center) := by
  have h : x ∈ (Move.shift (singleBall (refBall n ha)) p.center).zone := by
    rw [ref_shift ha hp]
    exact fun _ => (show p.radius < euclidean (x-p.center) from hp.trans_lt hx)
  have he := Move.shift_response hn hk p.center (fun _ => φ) h
  exact (congrArg (fun T : Rig n => (lift T hn hk (fun _ => φ)).f x) (ref_shift ha hp).symm).trans he

lemma signal_shift (hn : 2 ≤ n) (hk : 0 < k) (ha : 0 < a)
    (hp : p.radius = a) (hx : a < euclidean (x-p.center)) (d : Point n) :
    (solo hn hk p (drive k d p)).f x = planeWave k d p.center *
      (solo hn hk (refBall n ha) (drive k d (refBall n ha))).f (x-p.center) := by
  have h : x ∈ (Move.shift (singleBall (refBall n ha)) p.center).zone := by
    rw [ref_shift ha hp]
    exact fun _ => (show p.radius < euclidean (x-p.center) from hp.trans_lt hx)
  have he := Move.shift_incident hn hk p.center d h
  rw [ref_shift ha hp] at he
  exact he

def bound (M : ℝ) (x y : Point n) := M / euclidean (x-y)^spread n

def Control (hn : 2 ≤ n) (hk : 0 < k) (a M C : ℝ) : Prop :=
  ∀ p : Ball n, p.radius = a → ∀ x, M ≤ euclidean (x-p.center) → ∀ v w : Density n,
    ‖(solo hn hk p v).f x - (solo hn hk p w).f x‖ ≤ bound C x p.center * ‖v-w‖

theorem control_exists (hn : 2 ≤ n) (hk : 0 < k) (ha : 0 < a) :
    ∃ M C : ℝ, a < M ∧ 0 < C ∧ Control hn hk a M C := by
  let A := singleBall (refBall n ha)
  obtain ⟨D,hD⟩ := uniform_decay A hn hk
  obtain ⟨B,hB⟩ := farCriterion.mp hD
  refine ⟨max B (a+1),|D|+1,(lt_add_one _).trans_le (le_max_right _ _),by positivity,?_⟩
  intro p hp x hx v w
  let z := x-p.center
  have hz : a < euclidean z := (lt_add_one _).trans_le ((le_max_right _ _).trans hx)
  have he : z ∈ A.zone := fun _ => show a < euclidean (z-0) from by rwa [sub_zero]
  let V : A.Input := fun _ => v
  let W : A.Input := fun _ => w
  have hsub : (lift A hn hk V).f z - (lift A hn hk W).f z =
      (lift A hn hk (V-W)).f z :=
    (map_sub (evaluate A hn hk ⟨z,he⟩) V W).symm
  rw [solo_shift hn hk ha hp hz,solo_shift hn hk ha hp hz]
  change ‖(lift A hn hk V).f z - (lift A hn hk W).f z‖ ≤
    (|D|+1) / euclidean z ^ spread n * ‖v-w‖
  rw [hsub,div_mul_eq_mul_div]
  apply (le_div_iff₀' (Real.rpow_pos_of_pos (ha.trans hz) _)).mpr
  have ht : ‖V-W‖ ≤ ‖v-w‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl
  exact (hB z ((le_max_left _ _).trans hx) (V-W)).trans
    (mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      ht (norm_nonneg _) (by positivity))
end Size
end Passive
end
