import Passive.SharpThreshold

/-! A single physical arrangement witnessing the strict increase at a fixed clearance. -/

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

lemma through_fill (hn : 2 ≤ n) (hk : 0 < k) (m : ℕ) (hK : IsCompact K)
    (ho : IsOpen U) (hs : filled K ⊆ U) (hu : ContDiffOn ℝ 2 u U) (he : HelmholtzEquation k u U) :
    ByPackets k K (⟨u⟩ : JetField n m) := by
  intro e he'
  rcases K.eq_empty_or_nonempty with rfl|h
  · exact ⟨⟨0,Fin.elim0,Fin.elim0,fun j => j.elim0⟩,he',by simp⟩
  have hx : ContDiffOn ℝ m u U := (local_smooth hn hk ho hu he).of_le
    (WithTop.coe_le_coe.mpr le_top)
  let T : HelmholtzTarget n m k := ⟨filled K,U,u,h.mono (subset_filled K),
    compact_filled hn hK,hs,ho,hu,hx,connected_filled hn hK,he⟩
  let d := Interior.axis hn
  obtain ⟨P,hP⟩ := (Runge.herglotz hn m).approximation k hk _ d.property T e he'
  obtain ⟨Q,hQ⟩ := packet_form P k d.property
  refine ⟨Q,he',?_⟩
  rw [hQ]
  exact fun a x hx' => hP.2 a x (subset_filled K hx')

lemma first_error {u v : Point n → ℂ} {e : ℝ} (hm : 1 ≤ m)
    (h : CmError K (⟨u⟩ : JetField n m) ⟨v⟩ e) :
    CmError K (⟨u⟩ : JetField n 1) ⟨v⟩ e :=
  ⟨h.1,fun a x hx => h.2 ⟨a.val,a.property.trans hm⟩ x hx⟩

variable {p : Ball n} {d : Point n}

/-- One concrete experiment, independent of the jet order, is separated by
a positive amount from every field admitting free-packet approximation.
The same estimate applies to fields solving through all holes. -/
theorem Distinguishes.experiment (h : Distinguishes p k K b v) (hd : dot d d = 1) (R : ℝ) :
    ∃ (P : ExternalDirichletProblem n) (S : ScatteringSolution P),
      (P.k = k ∧ P.direction = d) ∧ P.configuration.clearance K b ∧
      Extends (singleBall p) R P.configuration ∧
      ∃ e : ℝ, 0 < e ∧ ∀ (m : ℕ), 1 ≤ m → ∀ u : Point n → ℂ,
        ByPackets k K (⟨u⟩ : JetField n m) →
        ¬ CmError K (⟨u⟩ : JetField n m) ⟨S.total⟩ e := by
  obtain ⟨e,he,hgap⟩ := h.2.2
  obtain ⟨w,hw⟩ := h.2.1 d hd 1 R _ (half_pos he)
  refine ⟨w.problem,w.witness.solution,w.fixed_incident,w.witness.clearance,hw,
    e/2/2,half_pos (half_pos he),?_⟩
  intro m hm u hp hu
  obtain ⟨A,hA⟩ := hp _ (half_pos (half_pos he))
  apply hgap _ (Runge.packet_contDiff A k 2) (Runge.packet_pde A k univ) 1 le_rfl
  simpa only [add_halves] using cm_error_triangle
    (first_error hm (cm_error_triangle hA hu)) w.witness.approximation

lemma no_inner_field (hn : 2 ≤ n) (hK : IsCompact K) {P : ExternalDirichletProblem n}
    (S : ScatteringSolution P) (m : ℕ) (hs : filled K ⊆ exterior P.configuration) :
    ByPackets P.k K (⟨S.total⟩ : JetField n m) :=
  through_fill hn P.frequency_pos m hK (exterior_open _) hs S.total_smooth S.total_helmholtz

/-- A fixed inner ball changes the first-jet closure at all sufficiently
small positive frequencies. The field in each experiment comes from one
physical configuration, even when compared to every order at once. -/
theorem physical_gap (hn : 2 ≤ n) (hK : IsCompact K) (hb : 0 < b) (h : ¬Blocked K b) :
    ∃ p : Ball n, Permitted K b (singleBall p) ∧
    ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ d : Point n, dot d d = 1 → ∀ R : ℝ,
    ∃ (P : ExternalDirichletProblem n) (S : ScatteringSolution P),
      (P.k = k ∧ P.direction = d) ∧ P.configuration.clearance K b ∧
      Extends (singleBall p) R P.configuration ∧
      ∃ e : ℝ, 0 < e ∧ ∀ (m : ℕ), 1 ≤ m → ∀ u : Point n → ℂ,
        ByPackets k K (⟨u⟩ : JetField n m) →
        ¬ CmError K (⟨u⟩ : JetField n m) ⟨S.total⟩ e := by
  obtain ⟨p,hp⟩ := room_for_ball hK hb h
  refine ⟨p,hp,?_⟩
  filter_upwards [any_room hn hK hp] with k hw d hd R
  obtain ⟨_,hv⟩ := hw
  exact hv.experiment hd R
end Sharp
end Passive
end
