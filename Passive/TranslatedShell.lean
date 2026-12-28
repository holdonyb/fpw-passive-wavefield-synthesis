import Passive.MovingOrigin
import Passive.PhysicalGap

/-! A strict value gap for arbitrary shell centers, including contact at the inner rim. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Move
open Physical Physical.Layer
open Cavity
variable {n : ℕ} {k : ℝ}
open Closure Sharp Conservation Conservation.Outer Boundary
variable {P : ExternalDirichletProblem n} {t r : ℝ}

def around (c : Point n) (t r : ℝ) : Set (Point n) :=
  {x | euclidean (x-c) ∈ Set.Icc t r}

lemma shift_packet (A : WavePacket n) (k : ℝ) (c : Point n) :
    ∃ B : WavePacket n, ∀ x, Runge.packet B k x = Runge.packet A k (x+c) := by
  refine ⟨⟨A.count,fun i => A.amplitude i * planeWave k (A.direction i) c,
    A.direction,A.unit⟩,?_⟩
  intro x
  unfold Runge.packet
  refine Finset.sum_congr rfl ?_
  intro i _
  change A.amplitude i * planeWave k (A.direction i) c * planeWave k (A.direction i) x =
    A.amplitude i * planeWave k (A.direction i) (x+c)
  simp only [planeWave,dotSum,Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

/-- The same physical experiment works for every enclosing thick shell.
The sphere center need not be the origin in the radiation condition. -/
theorem any_center (hn : 2 ≤ n) (S : ScatteringSolution P)
    (hc : P.configuration.balls ≠ []) (c : Point n) (ht : 0 < t) (htr : t < r)
    (hs : ∀ x ∈ P.configuration.carrier, euclidean (x-c) ≤ t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : WavePacket n,
      ∃ x ∈ around c t r, ε < ‖Runge.packet A P.k x - S.total x‖ := by
  let V := {x : Point n | t < euclidean x}
  let U := {x : Point n | t < euclidean (x-c)}
  have hU : IsOpen U := isOpen_lt continuous_const (econt.comp (continuous_id.sub continuous_const))
  have hE : U ⊆ exterior P.configuration :=
    fun x hx hx' => (not_lt.mpr (hs x hx')) hx
  let w := fun x => S.total (x+c)
  have hw (x) (hx : x ∈ V) : Regular P.k w x := by
    have hx' : x- -c ∈ U := by
      change t < euclidean (x- -c-c)
      rwa [sub_neg_eq_add,add_sub_cancel_right]
    have hh := classical_regular hn (RadialKernel.build hn P.frequency_pos) (exterior_open _)
      S.total_smooth S.total_helmholtz (hE hx')
    simpa only [sub_neg_eq_add] using reg_shift (-c) hh
  by_contra! hnop
  have hp : ByPackets P.k (shell n t r) (⟨w⟩ : JetField n 0) := by
    intro ε hε
    obtain ⟨A,hA⟩ := hnop _ (half_pos hε)
    obtain ⟨B,hB⟩ := shift_packet A P.k c
    refine ⟨B,hε,?_⟩
    rintro ⟨l,hl⟩ x hx
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    change ‖Runge.packet B P.k x - S.total (x+c)‖ < ε
    rw [hB]
    have hx' : x+c ∈ around c t r := by
      change euclidean (x+c-c) ∈ Set.Icc t r
      rw [add_sub_cancel_right]
      exact hx
    exact (hA _ hx').trans_lt (half_lt_self hε)
  obtain ⟨f,hf,heq⟩ := through_shell hn P.frequency_pos ht htr (u := w)
    (fun z hz => (twice (hw z hz)).contDiffWithinAt) (fun z hz => (hw z hz).pde) hp
  have hz : r • P.direction + c ∈ U := by
    change t < euclidean (r • P.direction + c - c)
    rw [add_sub_cancel_right,escale,abs_of_pos (ht.trans htr),euclidean,
      P.direction_unit,Real.sqrt_one,mul_one]
    exact htr
  have hg (x) : Regular P.k (fun z => f (z-c)) x := reg_shift c (hf _)
  apply no_entire hn S hc (fun z _ => (twice (hg z)).contDiffWithinAt)
    (fun z _ => (hg z).pde) (hE hz)
  filter_upwards [hU.eventually_mem hz] with x hx
  exact (heq (show x-c ∈ V from hx)).trans (congrArg S.total (sub_add_cancel x c))

theorem any_center_limits (hn : 2 ≤ n) (S : ScatteringSolution P)
    (hc : P.configuration.balls ≠ []) (c : Point n) (ht : 0 < t) (htr : t < r)
    (hs : ∀ x ∈ P.configuration.carrier, euclidean (x-c) ≤ t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (m : ℕ) (u : JetField n m),
      ByPackets P.k (around c t r) u →
      ∃ x ∈ around c t r, ε < ‖u.value x - S.total x‖ := by
  obtain ⟨δ,hδ,h⟩ := any_center hn S hc c ht htr hs
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro m u hu
  obtain ⟨A,hA⟩ := hu (δ/2) (half_pos hδ)
  obtain ⟨x,hx,he⟩ := h A
  refine ⟨x,hx,?_⟩
  have hL : ‖Runge.packet A P.k x - u.value x‖ < δ/2 := cm_error_controls_values hA x hx
  have ht' := he.trans_le (norm_sub_le_norm_sub_add_norm_sub _ (u.value x) _)
  linarith
end Move
end Passive
end
