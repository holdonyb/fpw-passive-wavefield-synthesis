import Passive.SplitArrays

/-! A continuous trace approximation property survives exact coupling across a uniform gap. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Move
open Physical Physical.Layer
open Cavity
variable {n : ℕ} {k : ℝ}

variable {X : Type} [TopologicalSpace X]
  {A T : X → Rig n} {F : ∀ t, Driver (A t) k} {H : ∀ t, Driver (T t) k}
  {s b L ε : ℝ}

lemma edge_add {a v y c : ℂ} (h : ‖a - (c-y)‖ ≤ ε)
    (g : ‖v-y‖ ≤ ε) : ‖a+v-c‖ ≤ ε+ε := by
  rw [show a+v-c = (a-(c-y)) + (v-y) by abel]
  exact (norm_add_le _ _).trans (add_le_add h g)

lemma covers {A T : Rig n} (G : Gap A T s) {x : Point n}
    (h : x ∈ A.zone) (g : x ∈ T.zone) : x ∈ G.union.zone := by
  rintro (i|j)
  · exact h i
  exact g j

theorem movable_union (hn : 2 ≤ n) (hk : 0 < k)
    (G : ∀ t, Gap (A t) (T t) s) (hb : b < s)
    (ha : ∀ t, (A t).Enclosed b) (f : Family F) (h : Family H)
    (hc : ∀ t, Splittable (G t) (F t) (H t) L) :
    Movable k (fun t => (G t).union) := by
  intro t W φ hφ hw J hj hz e he
  obtain ⟨U,V,hg,heq⟩ := (hc t).decompose hn hk W
  obtain ⟨D,hd⟩ := h.enclosed
  let J₁ := J ∪ (region n D ∩ {x | s ≤ euclidean x})
  let J₂ := J ∪ region n s
  have h₁ : IsCompact J₁ :=
    hj.union ((regcompact _ _).inter_right (isClosed_le continuous_const econt))
  have h₂ : IsCompact J₂ := hj.union (regcompact _ _)
  have hz₁ : J₁ ⊆ (A t).zone := by
    rintro x (hx|hx)
    · exact (G t).subA (hz hx)
    intro i
    apply lt_of_lt_of_le _ (elower _ _)
    linarith [ha t i,show s ≤ euclidean x from hx.2]
  have hz₂ : J₂ ⊆ (T t).zone :=
    union_subset (hz.trans (G t).subT) ((T t).controls (G t).outer)
  have hf₁ (i : (A t).J) (v : Sph n) :
      U.edge i v = φ (rim ((A t).b i) v.val) - V.f (rim ((A t).b i) v.val) := by
    apply eq_sub_iff_add_eq.mpr
    have hh := hw (.inl i) v
    rw [← hg] at hh
    exact hh
  have hf₂ (i : (T t).J) (v : Sph n) :
      V.edge i v = φ (rim ((T t).b i) v.val) - U.f (rim ((T t).b i) v.val) := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    have hh := hw (.inr i) v
    rw [← hg] at hh
    exact hh
  have hu := f.movable t U (fun x => φ x - V.f x) (fun i v =>
    (hφ (.inl i) v).sub (V.smooth _ ((T t).controls (G t).outer
      ((G t).inside i v))).smooth.continuousAt) hf₁ J₁ h₁ hz₁ (e/2) (half_pos he)
  have hv := h.movable t V (fun x => φ x - U.f x) (fun i v =>
    (hφ (.inr i) v).sub (U.smooth _ ((G t).farMem
      ((G t).beyond i v))).smooth.continuousAt) hf₂ J₂ h₂ hz₂ (e/2) (half_pos he)
  filter_upwards [hu,hv] with r hp hq
  obtain ⟨hp',P,hp₁,hp₂⟩ := hp
  obtain ⟨hq',Q,hq₁,hq₂⟩ := hq
  refine ⟨fun _ hx => covers (G r) (hp' (Or.inl hx)) (hq' (Or.inl hx)),
    (G r).merge P Q,?_,?_⟩
  · intro x hx
    rw [← heq x (hz hx)]
    exact (Gap.sumLip (hp₁ x (Or.inl hx)) (hq₁ x (Or.inl hx))).trans_eq (add_halves _)
  rintro (i|j) v
  · exact (edge_add (hp₂ i v) (hq₁ _ (Or.inr ((G r).inside i v)))).trans_eq (add_halves _)
  change ‖P.f (rim ((T r).b j) v.val) + Q.edge j v - _‖ ≤ _
  rw [add_comm]
  have hm : rim ((T r).b j) v.val ∈ J₁ :=
    Or.inr ⟨(rimBound _ _).trans (hd r j),((G r).beyond j v).le⟩
  exact (edge_add (hq₂ j v) (hp₁ _ hm)).trans_eq (add_halves _)

lemma Family.join (hn : 2 ≤ n) (hk : 0 < k)
    (G : ∀ t, Gap (A t) (T t) s) (hb : b < s) (ha : ∀ t, (A t).Enclosed b)
    (f : Family F) (h : Family H)
    {δ N : ℝ} (hN : 0 ≤ N) (hq : ∀ t, (H t).Cost s N) (hδ : 0 ≤ δ)
    (ht : ∀ t, LowTail (F t) s δ) (hs : δ*(1+N) ≤ 1/2)
    (R : ∀ t, Driver (G t).union k) (hr : ∀ t, (R t).Exact) : Family R := by
  have hc (t : X) := split_bound (G t) hN (hq t) (f.exact t) (h.exact t) hδ (ht t) hs
  exact ⟨movable_union hn hk G hb ha f h hc,hr,union_box G f h,
    union_tail hn hk G f h (by positivity) hc R hr⟩

theorem shift_family (hn : 2 ≤ n) (hk : 0 < k)
    (D : Rig n) {z : X → Point n} (hz : Continuous z)
    (hs : ∀ t, euclidean (z t) ≤ b) :
    Family (fun t => driver (shift D (z t)) hn hk) := by
  obtain ⟨p,_,hp⟩ := D.enclosure
  refine ⟨shift_movable hn hk D hz,fun _ => driver_exact _ _ _,
    ⟨p+b,fun t => shift_inside hp (hs t)⟩,?_⟩
  intro η hη
  obtain ⟨q,hq⟩ := (driver D hn hk).tail _ hη
  refine ⟨max p q + b, fun t x hx v w => ?_⟩
  have he : max p q < euclidean (x-z t) :=
    lt_of_lt_of_le (by linarith [hs t]) (elower _ _)
  have hy : x ∈ (shift D (z t)).zone := by
    rw [shift_zone]
    intro i
    apply lt_of_lt_of_le _ (elower _ _)
    linarith [hp i,le_max_left p q]
  change ‖(lift (shift D (z t)) hn hk v).f x - (lift (shift D (z t)) hn hk w).f x‖ ≤ _
  rw [shift_response hn hk _ _ hy,shift_response hn hk _ _ hy]
  exact hq _ ((le_max_right _ _).trans he.le) _ _
end Move
end Passive
end
