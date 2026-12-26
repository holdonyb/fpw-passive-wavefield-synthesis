import Passive.Closure

/-! Topology of filling bounded complementary components of an arbitrary compact set. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Cavity
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

variable {K : Set (Point n)} {x y : Point n}

/-- Fill every bounded complementary component. The component at points of K
is empty. Hence this definition includes K without any regularity hypothesis. -/
def filled (K : Set (Point n)) :=
  {x | Bornology.IsBounded (connectedComponentIn Kᶜ x)}

lemma subset_filled (K : Set (Point n)) : K ⊆ filled K := by
  intro x hx
  change Bornology.IsBounded (connectedComponentIn Kᶜ x)
  rw [connectedComponentIn_eq_empty (show x ∉ Kᶜ from not_not_intro hx)]
  exact Bornology.isBounded_empty

lemma same_fill (h : y ∈ connectedComponentIn Kᶜ x) :
    x ∈ filled K ↔ y ∈ filled K := by
  simp only [filled, mem_setOf_eq, connectedComponentIn_eq h]

lemma unbounded_component (hn : 2 ≤ n) (hK : IsCompact K) :
    ∃ x ∈ Kᶜ, (filled K)ᶜ = connectedComponentIn Kᶜ x ∧
      ∃ R : ℝ, filled K ⊆ closedBall 0 R := by
  obtain ⟨R,hR,h⟩ := Closure.cover hK
  obtain ⟨x,hx⟩ := (Interior.outside_connected hn hR).nonempty
  have ha : (closedBall (0:Point n) R)ᶜ ⊆ Kᶜ := compl_subset_compl.mpr h
  have hc := (Interior.outside_connected hn hR).isPreconnected.subset_connectedComponentIn hx ha
  have hb : x ∉ filled K := by
    intro hh
    obtain ⟨r,hr⟩ := isBounded_iff_subset_closedBall (0:Point n) |>.mp hh
    obtain ⟨y,hy⟩ := (Interior.outside_connected hn (hR.trans_le (le_max_left R r))).nonempty
    exact hy (closedBall_subset_closedBall (le_max_right R r)
      (hr (hc (fun h' => hy (closedBall_subset_closedBall (le_max_left R r) h')))))
  have he : (filled K)ᶜ = connectedComponentIn Kᶜ x := by
    ext y
    constructor
    · intro hy
      have ht : ¬connectedComponentIn Kᶜ y ⊆ closedBall 0 R :=
        fun h' => hy ((isBounded_iff_subset_closedBall _).mpr ⟨R,h'⟩)
      obtain ⟨z,hz,hz'⟩ := not_subset.mp ht
      rw [connectedComponentIn_eq (hc hz'), ← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn (fun h' => hy (subset_filled K h'))
    · exact fun hy h' => hb ((same_fill hy).mpr h')
  refine ⟨x,ha hx,he,R,?_⟩
  exact compl_subset_compl.mp (he.symm ▸ hc)

theorem compact_filled (hn : 2 ≤ n) (hK : IsCompact K) : IsCompact (filled K) := by
  obtain ⟨x,_,he,r,hr⟩ := unbounded_component hn hK
  refine (isCompact_closedBall _ _).of_isClosed_subset (isOpen_compl_iff.mp ?_) hr
  rw [he]
  exact hK.isClosed.isOpen_compl.connectedComponentIn

theorem connected_filled (hn : 2 ≤ n) (hK : IsCompact K) : IsConnected (filled K)ᶜ := by
  obtain ⟨x,hx,he,_⟩ := unbounded_component hn hK
  rw [he]
  exact ⟨⟨_,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩

lemma ball_compact (a : Ball n) : IsCompact a.carrier :=
  (Homeomorph.subRight a.center).isCompact_preimage.mpr (regcompact n a.radius)

lemma ball_connected (p : Ball n) : IsPreconnected p.carrier := by
  suffices Convex ℝ p.carrier from this.isPreconnected
  intro x hx y hy a b ha hb h
  change euclidean (x-p.center) ≤ p.radius at hx
  change euclidean (y-p.center) ≤ p.radius at hy
  change euclidean (a • x + b • y - p.center) ≤ p.radius
  rw [show a • x + b • y - p.center = a • (x-p.center) + b • (y-p.center) by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,h,one_smul]]
  refine (etri _ _).trans ?_
  rw [escale,escale,abs_of_nonneg ha,abs_of_nonneg hb]
  have he := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  rwa [← add_mul,h,one_mul] at he

lemma inside_or_disjoint (p : Ball n) (hp : p.carrier ⊆ Kᶜ) :
    p.carrier ⊆ filled K ∨ Disjoint p.carrier (filled K) := by
  by_cases ht : ∃ x ∈ p.carrier, x ∈ filled K
  · obtain ⟨x,hx,h⟩ := ht
    exact .inl fun _ hy =>
      (same_fill ((ball_connected p).subset_connectedComponentIn hx hp hy)).mp h
  exact .inr (Set.disjoint_left.mpr fun x hx hy => ht ⟨x,hx,hy⟩)
end Cavity
end Passive
end
