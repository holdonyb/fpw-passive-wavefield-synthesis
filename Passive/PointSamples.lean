import Passive.ExactSamples
import Mathlib.Analysis.Normed.Module.Connected

/-! Prescribe independent germs at finitely many points, including arbitrary complex values. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Move
open Physical Physical.Layer
open Cavity
variable {n : ℕ} {k : ℝ}
variable {d : Point n} {S : Finset (Point n)} {u : Point n → Point n → ℂ}

lemma finite_shape {K : Set (Point n)} (hn : 2 ≤ n) (hf : K.Finite) (h : K.Nonempty) :
    Shape K := by
  have hr : 1 < Module.rank ℝ (Point n) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    change 1 < Module.finrank ℝ (Fin n → ℝ)
    rw [Module.finrank_fin_fun]
    exact hn
  exact ⟨h,hf.isCompact,(hf.countable.isPathConnected_compl_of_one_lt_rank hr).isConnected⟩

lemma join_germs (h : ∀ x ∈ S, Germ k {x} (u x)) :
    ∃ v, Germ k (S : Set (Point n)) v ∧ ∀ x ∈ S, v =ᶠ[𝓝 x] u x := by
  classical
  obtain ⟨U,hu,hd⟩ := S.finite_toSet.t2_separation
  let v (t : Point n) := if ht : ∃ x ∈ S, t ∈ U x then u ht.choose t else 0
  have he (x) (hx : x ∈ S) : v =ᶠ[𝓝 x] u x := by
    filter_upwards [(hu x).2.eventually_mem (hu x).1] with t ht
    have a : ∃ z ∈ S, t ∈ U z := ⟨x,hx,ht⟩
    have b : a.choose = x := hd.elim a.choose_spec.1 hx
      (fun e => Set.disjoint_left.mp e a.choose_spec.2 ht)
    unfold v
    rw [dif_pos a,b]
  refine ⟨v,⟨{x | ∀ᶠ y in 𝓝 x, Regular k v y},isOpen_setOf_eventually_nhds,?_,
    fun _ ht => Filter.Eventually.self_of_nhds ht⟩,he⟩
  intro x hx
  filter_upwards [(h x hx).at_point (mem_singleton x),(he x hx).eventually_nhds]
    with t ht ht' using ht.congr ht'

lemma finite_domain (hn : 2 ≤ n) (h : ∀ x ∈ S, Germ k {x} (u x)) :
    ∃ (K : Set (Point n)) (v : Point n → ℂ), Shape K ∧ (S : Set (Point n)) ⊆ K ∧
      Germ k K v ∧ ∀ x ∈ S, v =ᶠ[𝓝 x] u x := by
  by_cases hs : S.Nonempty
  · obtain ⟨v,hv,he⟩ := join_germs h
    exact ⟨_,v,finite_shape hn S.finite_toSet (Finset.coe_nonempty.mpr hs),Subset.rfl,hv,he⟩
  have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
  exact ⟨{0},_,finite_shape hn (finite_singleton _) (singleton_nonempty _),
    by simp [he],germ_zero _ _,by simp [he]⟩

/-- The constraints are imposed on every physical solution. No compatibility
between different interpolation points is required. -/
def ExactAt (k : ℝ) (d : Point n) (S : Finset (Point n)) (q : ℕ)
    (test : (Point n → ℂ) → Point n → Prop) : Prop :=
  ∀ a : ℝ, 0 < a →
  ∀ b : ℝ, 0 < b → ∀ R : ℝ, ∃ P : ExternalDirichletProblem n,
    P.k = k ∧ P.direction = d ∧ P.configuration.clearance (S : Set (Point n)) b ∧
    q ≤ P.configuration.balls.length ∧ Equal.SameRadius P.configuration a ∧
    Equal.Separated P.configuration R ∧ Nonempty (ScatteringSolution P) ∧ RellichUnique P ∧
    ∀ V : ScatteringSolution P, ContDiffOn ℝ ∞ V.total (exterior P.configuration) ∧
      ∀ x ∈ S, test V.total x

theorem interpolate_germs (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (h : ∀ x ∈ S, Germ k {x} (u x)) (j q : ℕ) :
    ExactAt k d S q (fun v x => ∀ l : List (Fin n), l.length ≤ j →
      iteratedDirectionalDerivative l v x = iteratedDirectionalDerivative l (u x) x) := by
  obtain ⟨K,w,hK,hs,hw,he⟩ := finite_domain hn h
  have hA := interpolate hn hk hd hK hw hs 0 j q one_pos
  intro a ha b hb R
  obtain ⟨P,hk',hd',hc,hq,ha'',hr,hn',hu,hv⟩ := hA a ha b hb R
  refine ⟨P,hk',hd',⟨hb,fun p hp x hx => hc.2 p hp x (hs hx)⟩,hq,ha'',hr,hn',hu,fun V =>
    ⟨(hv V).1,?_⟩⟩
  intro x hx l hl
  exact ((hv V).2.2 x hx l hl).trans (Runge.iterated_congr (he x hx) l).eq_of_nhds

theorem interpolate_values (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (S : Finset (Point n)) (f : Point n → ℂ) (q : ℕ) :
    ExactAt k d S q (fun v x => v x = f x) := by
  let w (x y : Point n) := (f x / planeWave k d x) * planeWave k d y
  have hw (x) (_hx : x ∈ S) : Germ k {x} (w x) :=
    ⟨univ,isOpen_univ,subset_univ _,fun z _ => (Finish.plane_regular k hd z).mul _⟩
  have hA := interpolate_germs hn hk hd hw 0 q
  intro a ha b hb R
  obtain ⟨P,hk',hd',hc,hq,ha'',hr,hn',hu,hv⟩ := hA a ha b hb R
  refine ⟨P,hk',hd',hc,hq,ha'',hr,hn',hu,fun V => ⟨(hv V).1,?_⟩⟩
  intro x hx
  have hx' : planeWave k d x ≠ 0 := norm_ne_zero_iff.mp (by rw [planeNorm]; exact one_ne_zero)
  exact (show V.total x = w x x from (hv V).2 x hx [] le_rfl).trans
    (div_mul_cancel₀ _ hx')
end Move
end Passive
end
