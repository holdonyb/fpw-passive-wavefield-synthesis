import Passive.Experiments
import Passive.BFBrouwer

/-! Exact jet interpolation with simultaneous approximation by equal balls. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Move
open Physical Physical.Layer
open Cavity
variable {n : ℕ} {k : ℝ}
variable {K : Set (Point n)} {S : Finset (Point n)} {d : Point n}
  {u : Point n → ℂ} {ε : ℝ}

/-- Small errors in the finite sample space can be cancelled exactly.
The Brouwer ball is in the actual real space of compatible jets, with the
sup norm inherited from ordered coordinate derivatives. -/
theorem hit (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hK : Shape K) (hu : Germ k K u) (hS : (S : Set (Point n)) ⊆ K)
    (m q : ℕ) (he : 0 < ε) :
    ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → ∀ R : ℝ,
      ∃ v, Actual k d K q a b R v ∧ CmError K (⟨v⟩ : JetField n m) ⟨u⟩ ε ∧
        sample S m v = sample S m u := by
  let E := space k K S m hS
  obtain ⟨F,hf,h0,hv⟩ := vary_samples hn hk hd hK hu hS m
  obtain ⟨r,hr,hclose⟩ := hf.near_zero hn hk m hK.compact (half_pos he)
  let Y := closedBall (0 : E) r
  haveI : CompactSpace Y := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hp : Continuous (fun t : Y => t.val) := continuous_subtype_val
  have h := physical_family hn hk hd hK.compact hS hf hp m q (lt_min hr (half_pos he))
  intro a ha b hb R
  obtain ⟨G,hg,hA⟩ := h a ha b hb R
  let Z (t : Y) : E := ⟨sample S m (G t),G t,(hA t).1.germ hn,rfl⟩
  let z : E := ⟨sample S m u,u,hu,rfl⟩
  have hc : Continuous Z := hg.subtype_mk _
  let T (t : Y) := t.val - (Z t - z)
  have hbnd (t : Y) : ‖T t‖ ≤ r := by
    have hh : (T t).val = sample S m (F t.val) - sample S m (G t) := by
      rw [hv]
      change t.val.val - (sample S m (G t) - sample S m u) = _
      abel
    change ‖(T t).val‖ ≤ r
    rw [hh,norm_sub_rev]
    exact (sample_le hS (hA t).2).trans (min_le_left _ _)
  obtain ⟨t,ht⟩ := Brouwer.fixed_point hr T (hp.sub (hc.sub continuous_const)) hbnd
  refine ⟨G t,(hA t).1,?_,?_⟩
  · have ht' := hclose t.val t.property
    rw [h0] at ht'
    have hc' := cm_error_triangle (hA t).2 ht'
    exact ⟨he,fun l x hx => (hc'.2 l x hx).trans_le (by
      simpa only [add_halves] using add_le_add_left (min_le_right r (ε/2)) (ε/2))⟩
  · have hz : Z t = z := sub_eq_zero.mp (sub_eq_self.mp ht)
    exact congrArg Subtype.val hz

/-- Prescribed lower count, common radius and arbitrarily large surface gaps.
The discrete conditions and uniform approximation hold for *every* solution. -/
def Interpolation (k : ℝ) (d : Point n) (K : Set (Point n)) (u : Point n → ℂ)
    (S : Finset (Point n)) (m j q : ℕ) (ε : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a →
  ∀ b : ℝ, 0 < b → ∀ R : ℝ, ∃ P : ExternalDirichletProblem n,
    P.k = k ∧ P.direction = d ∧ P.configuration.clearance K b ∧
    q ≤ P.configuration.balls.length ∧ Equal.SameRadius P.configuration a ∧
    Equal.Separated P.configuration R ∧
    Nonempty (ScatteringSolution P) ∧ RellichUnique P ∧
    ∀ V : ScatteringSolution P,
      ContDiffOn ℝ ∞ V.total (exterior P.configuration) ∧
      CmError K (⟨V.total⟩ : JetField n m) ⟨u⟩ ε ∧
      ∀ x ∈ S, ∀ l : List (Fin n), l.length ≤ j →
        iteratedDirectionalDerivative l V.total x = iteratedDirectionalDerivative l u x

theorem interpolate (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hK : Shape K) (hu : Germ k K u) (hS : (S : Set (Point n)) ⊆ K)
    (m j q : ℕ) (he : 0 < ε) :
    Interpolation k d K u S m j q ε := by
  have h := hit hn hk hd hK hu hS (max m j) q he
  intro a ha b hb R
  obtain ⟨_,⟨P,W,⟨hk',hd',hc,hq,ha'',hr⟩,rfl⟩,hw,hs⟩ := h a ha b hb R
  refine ⟨P,hk',hd',hc,hq,ha'',hr,⟨W⟩,exterior_unique hn P,fun V =>
    ⟨(exterior_smooth hn V).1,⟨he,?_⟩,?_⟩⟩
  · intro l x hx
    change ‖iteratedDirectionalDerivative l.val V.total x -
      iteratedDirectionalDerivative l.val u x‖ < ε
    rw [exterior_jets hn V W _ (clearance_in_exterior hc hx)]
    exact hw.2 ⟨l.val,l.property.trans (le_max_left _ _)⟩ _ hx
  intro x hx l hl
  exact (exterior_jets hn V W _ (clearance_in_exterior hc (hS hx))).trans
    (sample_at hs hx l (hl.trans (le_max_right _ _)))

theorem interpolate_classical {U : Set (Point n)} (hn : 2 ≤ n)
    (hk : 0 < k) (hd : dot d d = 1) (hne : K.Nonempty)
    (hc : IsCompact K) (hcc : IsConnected Kᶜ) (ho : IsOpen U) (hi : K ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hp : HelmholtzEquation k u U)
    (hS : (S : Set (Point n)) ⊆ K)
    (m j q : ℕ) (he : 0 < ε) :
    Interpolation k d K u S m j q ε :=
  interpolate hn hk hd ⟨hne,hc,hcc⟩
    ⟨U,ho,hi,fun _ hx => classical_regular hn (RadialKernel.build hn hk) ho hu hp hx⟩
    hS m j q he

theorem interpolate_target {m : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hd : dot d d = 1) (T : HelmholtzTarget n m k)
    (hS : (S : Set (Point n)) ⊆ T.carrier) (j q : ℕ) (he : 0 < ε) :
    Interpolation k d T.carrier T.jets.value S m j q ε :=
  interpolate_classical hn hk hd T.carrier_nonempty T.carrier_compact
    T.complement_connected T.neighborhood_open T.carrier_subset_neighborhood
    T.field_smooth T.helmholtz hS m j q he
end Move
end Passive
end
