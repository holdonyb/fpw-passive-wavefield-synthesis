import Passive.FirstSamples
import Passive.TranslatedShell

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
open Passive Passive.Physical Passive.Physical.Layer Passive.Cavity Passive.Move

namespace A1Quant

variable {n : ℕ} {k a b R ε : ℝ} {d : Point n}
  {K U : Set (Point n)} {S : Finset (Point n)} {u : Point n → ℂ}

/- This tests a finite system of homogeneous real-linear conditions. Its coordinates
   come from the quotient by the actual germ image, with no choice of PDE generators. -/

def fullTable (k : ℝ) (d : Point n) (S : Finset (Point n)) (j p : ℕ)
    (T : Observations S j) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → ∀ R : ℝ,
    ∃ P : ExternalDirichletProblem n, Geometry k d (S : Set (Point n)) p a b R P ∧
      Nonempty (ScatteringSolution P) ∧ RellichUnique P ∧
      ∀ V : ScatteringSolution P, ContDiffOn ℝ ∞ V.total (exterior P.configuration) ∧
        sample S j V.total = T

theorem fullTable_iff_mem (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1) (j p : ℕ)
    (T : Observations S j) :
    fullTable k d S j p T ↔ T ∈ space k (S : Set (Point n)) S j Subset.rfl := by
  constructor
  · intro h
    obtain ⟨P,hg,⟨V⟩,_,hv⟩ := h 1 zero_lt_one 1 zero_lt_one 0
    have ha : Actual k d (S : Set (Point n)) p 1 1 0 V.total := ⟨P,V,hg,rfl⟩
    exact ⟨V.total,ha.germ hn,(hv V).2⟩
  · rintro ⟨v,⟨U,ho,hi,hu⟩,ht⟩
    have hg : ∀ x ∈ S, Germ k {x} v :=
      fun x hx => ⟨U,ho,singleton_subset_iff.mpr (hi hx),hu⟩
    have h := interpolate_germs hn hk hd (u := fun _ => v) (S := S) hg j p
    intro a ha b hb R
    obtain ⟨P,hk',hd',hc,hp,ha',hr,he,hq,hw⟩ := h a ha b hb R
    refine ⟨P,⟨hk',hd',hc,hp,ha',hr⟩,he,hq,fun V => ⟨(hw V).1,?_⟩⟩
    rw [← ht]
    funext t
    obtain ⟨x,i,l⟩ := t
    exact (hw V).2 x.val x.property (List.ofFn l)
      (List.length_ofFn.trans_le (Nat.le_of_lt_succ i.isLt))

theorem finite_tests (k : ℝ) (S : Finset (Point n)) (j : ℕ) :
    ∃ (r : ℕ) (L : Fin r → Observations S j →ₗ[ℝ] ℝ),
      ∀ T : Observations S j, T ∈ space k (S : Set (Point n)) S j Subset.rfl ↔
        ∀ i, L i T = 0 := by
  let E := space k (S : Set (Point n)) S j Subset.rfl
  let q : Observations S j →ₗ[ℝ] (Observations S j ⧸ E) := E.mkQ
  have hq (T : Observations S j) : q T = 0 ↔ T ∈ E :=
    Submodule.Quotient.mk_eq_zero E
  let B := Module.finBasis ℝ (Observations S j ⧸ E)
  refine ⟨Module.finrank ℝ (Observations S j ⧸ E),fun i => (B.coord i).comp q,?_⟩
  intro T
  constructor
  · intro h i
    change B.coord i (q T) = 0
    rw [(hq T).mpr h,map_zero]
  · intro h
    apply (hq T).mp
    have hz : ∀ i, B.repr (q T) i = 0 := by
      intro i
      have hi : B.coord i (q T) = 0 := h i
      rwa [Module.Basis.coord_apply] at hi
    exact (B.sum_repr (q T)).symm.trans (by simp [hz])

/- The same finite tests work before the incident direction and count are chosen. -/
theorem finite_tests_physical (hn : 2 ≤ n) (hk : 0 < k) (S : Finset (Point n)) (j : ℕ) :
    ∃ (r : ℕ) (L : Fin r → Observations S j →ₗ[ℝ] ℝ),
      ∀ d : Point n, dot d d = 1 → ∀ (p : ℕ) (T : Observations S j),
        fullTable k d S j p T ↔ ∀ i, L i T = 0 := by
  obtain ⟨r,L,hL⟩ := finite_tests k S j
  exact ⟨r,L,fun d hd p T => (fullTable_iff_mem hn hk hd j p T).trans (hL T)⟩

#print axioms fullTable_iff_mem
#print axioms finite_tests
#print axioms finite_tests_physical

end A1Quant
end
