import Passive.Synthesis

/-! A surjectivity criterion using an algebraic obstruction and two contracting maps. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Boundary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {p : E → E → ℂ} {T W : E → E}
/-- A map with a small two-sided remainder.  The regular part must turn
even *algebraic* functionals into vectors for the given pairing. -/
def Paired (p : E → E → ℂ) (T : E → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ V W : E → E,
    (∀ x y, ‖V x - V y‖ ≤ ε * ‖x-y‖) ∧
    (∀ x y, ‖W x - W y‖ ≤ ε * ‖x-y‖) ∧
    (∀ x y, p (V x) y = p x (W y)) ∧
    ∀ L : E →ₗ[ℂ] ℂ, ∃ z, ∀ x, L (T x - V x) = p x z

omit [NormedSpace ℂ E] in
lemma shift_onto [CompleteSpace E] {V : E → E}
    (h : ∀ x y, ‖V x - V y‖ ≤ (1/2 : ℝ) * ‖x - y‖) (z : E) :
    ∃ x, x + V x = z := by
  let f : E → E := fun x => z - V x
  have hf : ContractingWith ⟨1/2, by norm_num⟩ f := by
    refine ⟨NNReal.coe_lt_coe.mp (by change (1/2:ℝ) < 1; norm_num), LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (z - V x) (z - V y) ≤ (1/2:ℝ) * dist x y
    rw [dist_eq_norm, sub_sub_sub_cancel_left, dist_eq_norm, norm_sub_rev x y]
    exact h y x
  let x := ContractingWith.fixedPoint f hf
  have he : z - V x = x := hf.fixedPoint_isFixedPt
  exact ⟨x, (sub_eq_iff_eq_add.mp he).symm⟩

theorem resolve [CompleteSpace E] (D : Submodule ℂ E)
    (h₁ : ∀ x y z, p (x+y) z = p x z + p y z)
    (h₂ : ∀ x y z, p x (y+z) = p x y + p x z)
    (hT : Paired p T) (him : ∀ x, x + T x ∈ D)
    (hkill : ∀ z, (∀ x ∈ D, p x z = 0) → ∀ x, p x z = 0) :
    D = ⊤ := by
  obtain ⟨V,W,hv,hw,hvw,hreg⟩ := hT (1/2) (by norm_num)
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  refine bot_unique ?_
  intro L hL
  have hker := (Submodule.mem_dualAnnihilator L).mp hL
  obtain ⟨z,hz⟩ := hreg L
  obtain ⟨g,hg⟩ := shift_onto hw z
  have hrepr (y : E) : p y g = - L y := by
    obtain ⟨x,rfl⟩ := shift_onto hv y
    have hx := hker _ (him x)
    have hz' := hz x
    rw [map_add] at hx
    rw [map_sub,← hg,h₂,← hvw,← h₁] at hz'
    rw [← hz',map_add,← neg_eq_of_add_eq_zero_left hx]
    abel
  have hn := hkill g (fun x hx => by rw [hrepr,hker x hx,neg_zero])
  change L = 0
  ext x
  exact neg_eq_zero.mp ((hrepr x).symm.trans (hn x))

theorem Paired.add (h₁ : ∀ x y z, p (x+y) z = p x z + p y z)
    (h₂ : ∀ x y z, p x (y+z) = p x y + p x z)
    (hT : Paired p T) (hW : Paired p W) : Paired p (fun x => T x + W x) := by
  intro ε hε
  obtain ⟨V,V',hv,hv',he,hr⟩ := hT _ (half_pos hε)
  obtain ⟨Z,Z',hz,hz',he',hr'⟩ := hW _ (half_pos hε)
  have bound {A B : E → E}
      (ha : ∀ x y, ‖A x - A y‖ ≤ ε / 2 * ‖x-y‖)
      (hb : ∀ x y, ‖B x - B y‖ ≤ ε / 2 * ‖x-y‖) (x y : E) :
      ‖A x + B x - (A y + B y)‖ ≤ ε * ‖x-y‖ := by
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add (ha x y) (hb x y)).trans_eq (by ring))
  refine ⟨fun x => V x + Z x,fun x => V' x + Z' x,bound hv hz,bound hv' hz',?_,?_⟩
  · intro x y
    rw [h₁,h₂,he,he']
  · intro L
    obtain ⟨z,h⟩ := hr L
    obtain ⟨w,g⟩ := hr' L
    refine ⟨z+w,fun x => ?_⟩
    rw [add_sub_add_comm,map_add,h,g,h₂]

theorem Paired.sum {ι : Type} (s : Finset ι) (F : ι → E → E)
    (h₁ : ∀ x y z, p (x+y) z = p x z + p y z)
    (h₂ : ∀ x y z, p x (y+z) = p x y + p x z)
    (hF : ∀ i, Paired p (F i)) : Paired p (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have l (x : E) : p 0 x = 0 := by
      simpa using h₁ 0 0 x
    have r (x : E) : p x 0 = 0 := by
      simpa using h₂ x 0 0
    intro ε hε
    have h (x y : E) : ‖(0:E) - 0‖ ≤ ε * ‖x-y‖ := by simp; positivity
    exact ⟨fun _ => 0, fun _ => 0,h,h,fun x y => (l y).trans (r x).symm,
      fun L => ⟨0,fun x => by simp [r]⟩⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact Paired.add h₁ h₂ (hF i) ih

variable {ι : Type} [Fintype ι]

def listPair (p : E → E → ℂ) (x y : ι → E) : ℂ := ∑ i, p (x i) (y i)

theorem Paired.entry [DecidableEq ι] (i j : ι)
    (h₁ : ∀ x, p 0 x = 0) (h₂ : ∀ x, p x 0 = 0) (hT : Paired p T) :
    Paired (listPair p) (fun x : ι → E => Pi.single i (T (x j))) := by
  intro ε hε
  obtain ⟨V,Z,hv,hz,he,hr⟩ := hT _ hε
  have h {A : E → E} (ha : ∀ x y, ‖A x - A y‖ ≤ ε * ‖x-y‖)
      (s t : ι) (x y : ι → E) :
      ‖(Pi.single s (A (x t)) : ι → E) - Pi.single s (A (y t))‖ ≤ ε * ‖x-y‖ := by
    rw [← Pi.single_sub]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro l
    rw [Pi.single_apply]
    split
    · exact (ha _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) t) hε.le)
    · simp
      positivity
  have e₁ (x : E) (y : ι → E) : listPair p (Pi.single i x) y = p x (y i) := by
    unfold listPair
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ ne
      simp [Pi.single_eq_of_ne ne,h₁]
    · simp
  have e₂ (x : ι → E) (y : E) : listPair p x (Pi.single j y) = p (x j) y := by
    unfold listPair
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ ne
      simp [Pi.single_eq_of_ne ne,h₂]
    · simp
  refine ⟨fun x => Pi.single i (V (x j)),fun x => Pi.single j (Z (x i)),
    h hv i j,h hz j i,fun x y => ?_,fun L => ?_⟩
  · rw [e₁,e₂,he]
  · obtain ⟨z,hz⟩ := hr (L.comp (LinearMap.single ℂ (fun _ : ι => E) i))
    refine ⟨Pi.single j z, fun x => ?_⟩
    rw [e₂,← Pi.single_sub]
    exact hz (x j)

theorem Paired.matrix (F : ι → ι → E → E)
    (h₁ : ∀ x y z, p (x+y) z = p x z + p y z)
    (h₂ : ∀ x y z, p x (y+z) = p x y + p x z)
    (h : ∀ i j, Paired p (F i j)) :
    Paired (listPair p) (fun x : ι → E => fun i => ∑ j, F i j (x j)) := by
  classical
  let U (i j : ι) (x : ι → E) : ι → E := Pi.single i (F i j (x j))
  have hu (i j : ι) : Paired (listPair p) (U i j) :=
    Paired.entry i j (fun x => by simpa using h₁ 0 0 x)
      (fun x => by simpa using h₂ x 0 0) (h i j)
  have ha (x y z : ι → E) : listPair p (x+y) z = listPair p x z + listPair p y z := by
    simp [listPair,h₁,Finset.sum_add_distrib]
  have hb (x y z : ι → E) : listPair p x (y+z) = listPair p x y + listPair p x z := by
    simp [listPair,h₂,Finset.sum_add_distrib]
  have he : (fun x : ι → E => fun i => ∑ j, F i j (x j)) =
      fun x : ι → E => ∑ i, ∑ j, U i j x := by
    funext x i
    simp [U,Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact Paired.sum Finset.univ _ ha hb (fun i => Paired.sum Finset.univ (U i) ha hb (hu i))
end Boundary
end Passive
end
