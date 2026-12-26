import Passive.RadialCurrent

/-! Common definitions for far testing of the homogeneous exterior problem. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n m : ℕ} {k : ℝ} {d : Point n} {K : Set (Point n)}

/-- The x-dependent factor in the gradient of cutoff(a,b) squared. -/
def slope (a b : ℝ) (x : Point n) : ℝ :=
  4 * cutoff a b x * deriv (profile a b) (dot x x)

/-- Bilinear, not sesquilinear, flux. -/
def pairFlux (a b : ℝ) (u v : Point n → ℂ) (x : Point n) : ℂ :=
  (slope a b x : ℂ) * (v x * D x u x - u x * D x v x)

/-- Bounded spherical amplitude and bounded scaled radial derivative. -/
def WaveBound (v : Point n → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, ∀ x : Point n, B ≤ euclidean x →
    euclidean x ^ spread n * ‖v x‖ ≤ C ∧
    euclidean x ^ spread n * ‖D (ray x) v x‖ ≤ C

end Conservation
end Passive
end
