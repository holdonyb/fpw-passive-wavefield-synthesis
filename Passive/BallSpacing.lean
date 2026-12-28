import Passive.PrescribedScale

/-! Pairwise and observation gaps after joining two finite arrays. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Equal
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open Physical.Beam WeakLayer
variable {h t τ : ℝ}

def Common (A : Rig n) (a : ℝ) : Prop := ∀ i, (A.b i).radius = a

def Spaced (A : Rig n) (a B : ℝ) : Prop :=
  Common A a ∧ ∀ i j, i ≠ j →
    B + (A.b i).radius + (A.b j).radius < euclidean ((A.b i).center - (A.b j).center)

variable {A T : Rig n} {a B r s : ℝ}

lemma Spaced.mono (h : Spaced A a s) (he : B ≤ s) : Spaced A a B :=
  ⟨h.1,fun i j hij => lt_of_le_of_lt (add_le_add_left (add_le_add_left he _) _) (h.2 i j hij)⟩

lemma cross_gap (G : Gap A T s) (ha : A.Enclosed r) (hs : r+B ≤ s)
    (i : A.J) (j : T.J) :
    B + (A.b i).radius + (T.b j).radius < euclidean ((A.b i).center - (T.b j).center) := by
  rw [ecomm]
  apply lt_of_lt_of_le _ (elower _ _)
  linarith [ha i,G.outer j]

lemma spaced_union (G : Gap A T s) (ha : A.Enclosed r) (hs : r+B ≤ s)
    (h : Spaced A a B) (g : Spaced T a B) : Spaced G.union a B := by
  constructor
  · rintro (i|i)
    · exact h.1 i
    exact g.1 i
  rintro (i|i) (j|j) hij
  · exact h.2 i j (fun e => hij (congrArg Sum.inl e))
  · exact cross_gap G ha hs i j
  · rw [ecomm,add_right_comm]
    exact cross_gap G ha hs j i
  exact g.2 i j (fun e => hij (congrArg Sum.inr e))
end Equal
end Passive
end
