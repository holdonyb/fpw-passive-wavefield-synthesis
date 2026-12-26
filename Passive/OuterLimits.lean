import Passive.OuterRunge
import Passive.FarPlane
import Passive.FarTests
import Passive.LocalControl

/-! Interior control turns uniform far-field asymptotics into convergence of
both shell pairings, one for the pole and one for its conjugate. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open Closure
open scoped ComplexConjugate
variable {a b ε δ : ℝ} {x d : Point n} {u v w : Point n → ℂ}

namespace Outer

/-- On local Helmholtz solutions, uniform value error in an open neighborhood
already controls the shell integral. -/
lemma L_local (hn : 2 ≤ n) (hk : 0 < k) (ha : 0 < a) (hab : a < b)
    (hu : ShellSmooth a b u) {U : Set (Point n)} (hU : IsOpen U)
    (hsub : shell n a b ⊆ U) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v w : Point n → ℂ,
      (∀ x ∈ U, Regular k v x) → (∀ x ∈ U, Regular k w x) →
      (∀ x ∈ U, ‖v x - w x‖ < δ) → ‖L a b u v - L a b u w‖ < ε := by
  obtain ⟨η,hη,hL⟩ := L_uniform ha hab hu hε
  obtain ⟨δ,hδ,he⟩ := interior_control hn hk 1 (shell_compact n a b) hU hsub hη
  refine ⟨δ,hδ,fun v w hv hw h => ?_⟩
  have hv₂ : ContDiffOn ℝ 2 v U := fun x hx => (twice (hv x hx)).contDiffWithinAt
  have hw₂ : ContDiffOn ℝ 2 w U := fun x hx => (twice (hw x hx)).contDiffWithinAt
  have hc := he v w hv₂ (hv₂.of_le (by norm_num)) (fun x hx => (hv x hx).pde)
    hw₂ (hw₂.of_le (by norm_num)) (fun x hx => (hw x hx).pde) h
  exact hL _ _ (fun x hx => twice (hv x (hsub hx))) (fun x hx => twice (hw x (hsub hx))) hc

def scaledPole (R : Radial n k) (d : Point n) (r : ℝ) (x : Point n) :=
  outgoingScale n k r * pole R (r • d) x

def scaledPlane (R : Radial n k) (d : Point n) (x : Point n) :=
  R.c * planeWave k (-d) x

lemma source_length (hd : dot d d = 1) {r : ℝ} (hr : 0 < r) :
    euclidean (r • d) = r := by
  rw [Beam.escale hr.le, Beam.eunit hd, mul_one]

lemma negative_unit (hd : dot d d = 1) : dot (-d) (-d) = 1 := by
  simp [dot] at hd ⊢
  exact hd

/-- Both scaled tests have limits on the fixed shell. The conjugation of a
test leaves the first argument of the functional unchanged. -/
lemma L_limits (R : Radial n k) (hn : 2 ≤ n) (hk : 0 < k)
    (ha : 0 < a) (hab : a < b) (hu : ShellSmooth a b u) (hd : dot d d = 1) :
    Tendsto (fun r => L a b u (scaledPole R d r)) atTop (𝓝 (L a b u (scaledPlane R d))) ∧
    Tendsto (fun r => L a b u (fun x => conj (scaledPole R d r x))) atTop
      (𝓝 (L a b u (fun x => conj (scaledPlane R d x)))) := by
  let U := {x : Point n | euclidean x < b+1}
  have hU : IsOpen U := isOpen_lt econt continuous_const
  have hsub : shell n a b ⊆ U := fun _ hx => hx.2.trans_lt (lt_add_one _)
  have hplane (x : Point n) (_ : x ∈ U) : Regular k (scaledPlane R d) x :=
    (Finish.plane_regular k (negative_unit hd) x).mul _
  have hpair (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ r in atTop,
        ‖L a b u (scaledPole R d r) - L a b u (scaledPlane R d)‖ < ε ∧
        ‖L a b u (fun x => conj (scaledPole R d r x)) -
         L a b u (fun x => conj (scaledPlane R d x))‖ < ε := by
    obtain ⟨δ,hδ,h⟩ := L_local hn hk ha hab hu hU hsub hε
    filter_upwards [pole_plane_error R hd (b+1) hδ,
      eventually_gt_atTop (b+1)] with r hr hr'
    have hy : b+1 < euclidean (r • d) := by rwa [source_length hd (by linarith : 0 < r)]
    have hpole (x : Point n) (hx : x ∈ U) : Regular k (scaledPole R d r) x :=
      (pole_regular_on R (lt_trans hx hy)).mul _
    have hh (x : Point n) (hx : x ∈ U) :
        ‖scaledPole R d r x - scaledPlane R d x‖ < δ := hr x (le_of_lt hx)
    refine ⟨h _ _ hpole hplane hh, h _ _ (fun x hx => conjugate_regular (hpole x hx))
      (fun x hx => conjugate_regular (hplane x hx)) ?_⟩
    intro x hx
    rw [← map_sub, Complex.norm_conj]
    exact hh x hx
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hpair ε hε] with r hr
    rw [dist_eq_norm]
    exact hr.1
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hpair ε hε] with r hr
    rw [dist_eq_norm]
    exact hr.2

end Outer
end Conservation
end Passive
end
