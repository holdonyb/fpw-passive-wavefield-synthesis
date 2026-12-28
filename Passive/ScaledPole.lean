import Passive.SignalProfile

/-! Uniform optical estimates for translated point tests when the source radius varies. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Size
open Physical Physical.Layer
open Cavity Conservation Conservation.Outer Boundary Sharp Closure Equal
variable {n : ℕ} {k : ℝ}
open Optic
variable {B W ε : ℝ} {x y d : Point n}

/-- Uniformity in the source direction, including a moving receiver. -/
lemma pole_window (R : Radial n k) (B : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, ∀ y, D ≤ euclidean y → ∀ x, euclidean x ≤ B →
      ‖outgoingScale n k (euclidean y) * pole R y x -
        R.c * planeWave k (-ray y) x‖ < ε := by
  let X := Point n × region n B
  let l := comap (fun t : X => euclidean t.1) atTop
  have hy : Tendsto (fun t : X => euclidean t.1) l atTop := tendsto_comap
  have hx : ∀ᶠ t in l, euclidean t.2.val ≤ B := Eventually.of_forall fun t => t.2.property
  have hh := (pole_plane_moving R (y := Prod.fst) (x := fun t : X => t.2.val) hy hx).eventually_lt_const hε
  obtain ⟨D,hD⟩ := eventually_atTop.1 (eventually_comap.mp hh)
  exact ⟨D,fun y hd x hx => hD (euclidean y) hd (y,⟨x,hx⟩) rfl⟩

def multiplier (k : ℝ) (d : Point n) (W : ℝ) (y : Point n) :=
  amp n W (euclidean y) * cis k (euclidean y) * planeWave k d y

lemma size_bound (hn : 2 ≤ n) (k : ℝ) (d : Point n)
    (hW : 0 < W) (hy : W/2 ≤ euclidean y) :
    ‖multiplier k d W y‖ ≤ 2^spread n := by
  have hp : 0 < euclidean y := by linarith
  rw [multiplier,norm_mul,norm_mul,cisNorm,planeNorm,mul_one,mul_one,amp,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (div_pos hW hp) _)]
  exact Real.rpow_le_rpow (div_pos hW hp).le ((div_le_iff₀ hp).mpr (by linarith)) (spreadPos hn).le

lemma size_identity (k : ℝ) (d : Point n) (hW : 0 < W) (hy : 0 < euclidean y) :
    multiplier k d W y * outgoingScale n k (euclidean y) =
      ((W^spread n : ℝ):ℂ) * planeWave k d y := by
  have h1 : cis k (euclidean y) * cis (-k) (euclidean y) = 1 := by
    rw [cisNeg,← cisAdd,add_neg_cancel]
    simp [cis]
  have h2 : amp n W (euclidean y) * ((euclidean y ^ spread n : ℝ):ℂ) =
      ((W^spread n : ℝ):ℂ) := by
    rw [amp,← Complex.ofReal_mul,Real.div_rpow hW.le hy.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy _).ne']
  rw [multiplier,outgoingScale,← h2]
  linear_combination amp n W (euclidean y) * (euclidean y ^ spread n : ℝ) * planeWave k d y * h1

lemma focus_cont (k : ℝ) (d : Point n) (W : ℝ) (y : Point n) :
    Continuous (focus k d W y) :=
  continuous_const.mul (planeWave_contDiff _ _).continuous

lemma focus_approx (hn : 2 ≤ n) (R : Radial n k) (d : Point n)
    (B : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, ∀ y, D ≤ euclidean y → ∀ W : ℝ, 0 < W → W/2 ≤ euclidean y →
      ∀ x, euclidean x ≤ B →
      ‖((W^spread n : ℝ):ℂ) * planeWave k d y * pole R y x -
        R.c * focus k d W y x‖ < ε := by
  have h2 : 0 < (2:ℝ)^spread n := by positivity
  obtain ⟨D,hD⟩ := pole_window R B (div_pos hε h2)
  refine ⟨D,fun y hy W hW hw x hx => ?_⟩
  rw [← size_identity k d hW (show 0 < euclidean y by linarith)]
  have eq : R.c * focus k d W y x =
      multiplier k d W y * (R.c * planeWave k (-ray y) x) := by
    unfold multiplier amp focus
    ring
  rw [eq,mul_assoc,← mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_right (size_bound hn k d hW hw) (norm_nonneg _)).trans_lt
    ((lt_div_iff₀' h2).mp (hD _ hy _ hx))
end Size
end Passive
end
