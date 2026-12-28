import Passive.FirstSamples
import Passive.TranslatedShell

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
open Passive Passive.Physical Passive.Physical.Layer Passive.Cavity Passive.Move

namespace A1Quant

variable {n : ℕ} {k a b R ε : ℝ} {d : Point n}
  {K U : Set (Point n)} {S : Finset (Point n)} {u : Point n → ℂ}

variable {m : ℕ}

/- Retain the entire inner family. Each additional closed ball must be remote
   from 0, from K, and from every other ball, including each retained ball. -/
def distant (A : Rig n) (K : Set (Point n)) (a R : ℝ) (c : Configuration n) : Prop :=
  (∀ i, A.b i ∈ c.balls) ∧
  ∀ z ∈ c.balls, (∃ i, A.b i = z) ∨
    (z.radius = a ∧ (∀ y ∈ z.carrier, R < euclidean y) ∧
     (∀ x ∈ K, ∀ y ∈ z.carrier, R < euclidean (x-y)) ∧
     ∀ w ∈ c.balls, z ≠ w → ∀ y ∈ z.carrier, ∀ t ∈ w.carrier, R < euclidean (y-t))

theorem distant_of_adds {C : ℝ} (hC : 0 < C) (hK : ∀ x ∈ K, euclidean x ≤ C)
    {A : Rig n} {c : Configuration n} (h : Equal.Adds A a (R+C+1) c) :
    distant A K a R c := by
  refine ⟨h.1,?_⟩
  intro z hz
  rcases h.2 z hz with h0 | ⟨hr,ha,hg⟩
  · exact Or.inl h0
  have hy : ∀ y ∈ z.carrier, R + C + 1 < euclidean y := by
    intro y hzy
    change euclidean (y-z.center) ≤ z.radius at hzy
    have ht := etris z.center y 0
    simp only [sub_zero,ecomm z.center y] at ht
    linarith
  refine Or.inr ⟨ha,fun y hzy => lt_trans (by linarith) (hy y hzy),?_,?_⟩
  · intro x hx y hzy
    have ht := etris y x 0
    simp only [sub_zero,ecomm y x] at ht
    linarith [hK x hx,hy y hzy]
  · intro w hw hne y hzy t hwt
    change euclidean (y-z.center) ≤ z.radius at hzy
    change euclidean (t-w.center) ≤ w.radius at hwt
    rw [ecomm] at hzy
    linarith [hg w hw hne, etris z.center y w.center, etris y t w.center]

/- A may depend on ε. It is chosen before a and R. No claim of a positive
   number of extras or of further separation between two inner balls. -/
def withDistant (k : ℝ) (d : Point n) (K : Set (Point n)) (g : JetField n m) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : Rig n,
    (A.config.clearance K b ∧ ∀ i, (A.b i).carrier ⊆ filled K) ∧
    ∀ a : ℝ, 0 < a → ∀ R : ℝ, ∃ P : ExternalDirichletProblem n,
      P.k = k ∧ P.direction = d ∧ P.configuration.clearance K b ∧
      distant A K a R P.configuration ∧
      Nonempty (ScatteringSolution P) ∧ RellichUnique P ∧
      ∀ V : ScatteringSolution P, ContDiffOn ℝ ∞ V.total (exterior P.configuration) ∧
        CmError K ⟨V.total⟩ g (ε/2)

theorem clearance_iff (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hK : IsCompact K) (g : JetField n m) (b : ℝ) :
    (Closure.AtClearance k d K g b ↔ withDistant k d K g b) ∧
    (ByLocal k K g b ↔ withDistant k d K g b) ∧
    (ByInner k K g b ↔ withDistant k d K g b) := by
  have he : Closure.AtClearance k d K g b ↔ withDistant k d K g b := by
    constructor
    · intro ht ε hε
      obtain ⟨A,hA,h⟩ := (Equal.common_additions hn hk hd hK).mp ht _ (half_pos hε)
      obtain ⟨C,hC,hB⟩ := ebound hK
      refine ⟨A,hA,?_⟩
      intro a ha R
      obtain ⟨w,hw⟩ := h a ha (R+C+1)
      have hc := w.witness.clearance
      refine ⟨w.problem,w.fixed_incident.1,w.fixed_incident.2,hc,
        distant_of_adds hC hB hw,⟨w.witness.solution⟩,exterior_unique hn w.problem,?_⟩
      intro V
      refine ⟨(exterior_smooth hn V).1, half_pos hε, ?_⟩
      intro l x hx
      change ‖iteratedDirectionalDerivative l.val V.total x - g.jet l x‖ < ε/2
      rw [exterior_jets hn V w.witness.solution l.val (clearance_in_exterior hc hx)]
      exact w.witness.approximation.2 l x hx
    · intro h ε hε
      obtain ⟨_,_,ht⟩ := h ε hε
      obtain ⟨P,hk',hd',hc,_,⟨W⟩,_,hw⟩ := ht 1 zero_lt_one 0
      refine ⟨⟨P,⟨hk',hd'⟩,W,hc,(hw W).1.of_le (WithTop.coe_le_coe.mpr le_top),hε,?_⟩⟩
      intro l x hx
      exact ((hw W).2.2 l x hx).trans (half_lt_self hε)
  obtain ⟨hl,hi⟩ := fixed_clearance (g := g) (b := b) hn hk hd hK
  exact ⟨he,hl.symm.trans he,hi.symm.trans he⟩

theorem clearance_empty (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hb : 0 < b) (g : JetField n m) :
    withDistant k d ∅ g b := by
  apply (clearance_iff hn hk hd isCompact_empty g b).1.mp
  intro ε hε
  let P : ExternalDirichletProblem n := ⟨k,d,⟨[],by simp⟩,hk,hd⟩
  obtain ⟨W⟩ := exterior_existence hn P
  exact ⟨⟨P,⟨rfl,rfl⟩,W,⟨hb,fun _ _ _ hx => hx.elim⟩,
    (exterior_smooth hn W).1.of_le (WithTop.coe_le_coe.mpr le_top),
    hε,fun _ _ hx => hx.elim⟩⟩

#print axioms distant_of_adds
#print axioms clearance_iff
#print axioms clearance_empty

end A1Quant
end
