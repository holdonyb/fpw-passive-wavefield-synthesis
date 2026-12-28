import Passive.FirstSamples
import Passive.TranslatedShell

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
open Passive Passive.Physical Passive.Physical.Layer Passive.Cavity Passive.Move

namespace A1Quant

variable {n : ℕ} {k a b R ε : ℝ} {d : Point n}
  {K U : Set (Point n)} {S : Finset (Point n)} {u : Point n → ℂ}

/- Independent C² germs need neither common neighborhoods nor a priori high derivatives. -/
theorem independent_classical (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (v : Point n → Point n → ℂ) (h : ∀ x ∈ S, ∃ U : Set (Point n),
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 2 (v x) U ∧ HelmholtzEquation k (v x) U)
    (j p : ℕ) :
    ExactAt k d S p (fun w x => ∀ l : List (Fin n), l.length ≤ j →
      iteratedDirectionalDerivative l w x = iteratedDirectionalDerivative l (v x) x) := by
  refine interpolate_germs hn hk hd (u := v) (S := S) ?_ j p
  intro x hx
  obtain ⟨U,ho,hi,hs,he⟩ := h x hx
  exact ⟨U,ho,singleton_subset_iff.mpr hi,
    fun _ hy => classical_regular hn (RadialKernel.build hn hk) ho hs he hy⟩

/- No values at nonsample points are required from the caller. -/
theorem prescribed_first (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (f : ↥S → ℂ) (g : ↥S → Fin n → ℂ) (p : ℕ) (ha : 0 < a) (hb : 0 < b) (R : ℝ) :
    ∃ P : ExternalDirichletProblem n,
      P.k = k ∧ P.direction = d ∧ P.configuration.clearance (S : Set (Point n)) b ∧
      p ≤ P.configuration.balls.length ∧ (∀ z ∈ P.configuration.balls, z.radius = a) ∧
      Equal.Separated P.configuration R ∧ Nonempty (ScatteringSolution P) ∧ RellichUnique P ∧
      ∀ W : ScatteringSolution P, ContDiffOn ℝ ∞ W.total (exterior P.configuration) ∧
        ∀ x : ↥S, W.total x.val = f x ∧
          ∀ i : Fin n, fderiv ℝ W.total x.val (Pi.single i 1) = g x i := by
  classical
  let F (x : Point n) := if h : x ∈ S then f ⟨x,h⟩ else 0
  let G (x : Point n) := if h : x ∈ S then g ⟨x,h⟩ else 0
  obtain ⟨P,hk',hd',hc,hp,ha',hr,he,hu,hv⟩ :=
    interpolate_first hn hk hd S F G p a ha b hb R
  refine ⟨P,hk',hd',hc,hp,ha',hr,he,hu,fun W => ⟨(hv W).1,?_⟩⟩
  rintro ⟨x,hx⟩
  simpa only [F,G,dif_pos hx,directionalDerivative] using (hv W).2 x hx

/- Both directions, including the empty table. Tests beyond j are ignored. -/
def inGermImage (k : ℝ) (S : Finset (Point n)) (j : ℕ)
    (T : Point n → List (Fin n) → ℂ) : Prop :=
  ∀ x ∈ S, ∃ v, Germ k {x} v ∧ ∀ l : List (Fin n), l.length ≤ j →
    iteratedDirectionalDerivative l v x = T x l

theorem independent_iff (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (T : Point n → List (Fin n) → ℂ) (j p : ℕ) :
    ExactAt k d S p (fun v x => ∀ l : List (Fin n), l.length ≤ j →
      iteratedDirectionalDerivative l v x = T x l) ↔ inGermImage k S j T := by
  constructor
  · intro h
    obtain ⟨P,hk',hd',hc,hp,ha,hr,⟨V⟩,_,hv⟩ := h 1 zero_lt_one 1 zero_lt_one 0
    have hA : Actual k d (S : Set (Point n)) p 1 1 0 V.total :=
      ⟨P,V,⟨hk',hd',hc,hp,ha,hr⟩,rfl⟩
    obtain ⟨U,ho,hi,hu⟩ := hA.germ hn
    intro x hx
    exact ⟨V.total,⟨U,ho,singleton_subset_iff.mpr (hi hx),hu⟩,(hv V).2 x hx⟩
  · intro h
    have hall : ∀ x : Point n, ∃ v, x ∈ S → Germ k {x} v ∧
        ∀ l : List (Fin n), l.length ≤ j → iteratedDirectionalDerivative l v x = T x l := by
      intro x
      by_cases hx : x ∈ S
      · obtain ⟨v,hh⟩ := h x hx
        exact ⟨v,fun _ => hh⟩
      exact ⟨fun _ => 0,fun hx' => (hx hx').elim⟩
    choose v hv using hall
    have hA := interpolate_germs hn hk hd (S := S) (u := v) (fun x hx => (hv x hx).1) j p
    intro a ha b hb R
    obtain ⟨P,hk',hd',hc,hp,ha',hr,he,hu,hw⟩ := hA a ha b hb R
    refine ⟨P,hk',hd',hc,hp,ha',hr,he,hu,fun W => ⟨(hw W).1,?_⟩⟩
    intro x hx l hl
    exact ((hw W).2 x hx l hl).trans ((hv x hx).2 l hl)

theorem permuted {x : Point n} {l r : List (Fin n)} (hp : l.Perm r)
    (hg : ∀ᶠ z in 𝓝 x, Regular k u z) :
    iteratedDirectionalDerivative l u =ᶠ[𝓝 x] iteratedDirectionalDerivative r u := by
  induction hp with
  | nil => exact Filter.EventuallyEq.rfl
  | cons i _ ih => exact dcongr ih (Pi.single i 1)
  | swap i j s =>
      filter_upwards [hg.eventually_nhds] with z hz
      exact dcomm (iter_reg hz s).smooth _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/- Necessary identities of arbitrary finite order. No algebraic converse is assumed. -/
theorem algebraic_tests {j : ℕ} {T : Point n → List (Fin n) → ℂ}
    (h : inGermImage k S j T) {x : Point n} (hx : x ∈ S) :
    (∀ l r : List (Fin n), l.Perm r → l.length ≤ j → T x l = T x r) ∧
    (∀ l : List (Fin n), l.length + 2 ≤ j →
      (∑ i : Fin n, T x (i :: i :: l)) + (k : ℂ)^2 * T x l = 0) := by
  obtain ⟨v,hg,hv⟩ := h x hx
  have hf := hg.at_point (mem_singleton x)
  constructor
  · intro l r hp hl
    have hr : r.length ≤ j := hp.length_eq.symm.trans_le hl
    exact (hv l hl).symm.trans ((permuted hp hf).eq_of_nhds.trans (hv r hr))
  · intro l hl
    have ht : l.length ≤ j := ((Nat.le_succ l.length).trans (Nat.le_succ (l.length+1))).trans hl
    have hsum : (∑ i : Fin n, T x (i :: i :: l)) =
        ∑ i : Fin n, iteratedDirectionalDerivative (i :: i :: l) v x :=
      Finset.sum_congr rfl (fun i _ => (hv (i :: i :: l) hl).symm)
    rw [hsum,← hv l ht]
    exact (iter_reg hf l).pde

/- A table with value one and all pure second partials zero is impossible at k>0. -/
theorem impossible_second (hk : 0 < k) (x : Point n) (p : ℕ) :
    ¬ ExactAt k d {x} p (fun v y => v y = 1 ∧
      ∀ i : Fin n, secondDirectionalDerivative i v y = 0) := by
  intro h
  obtain ⟨P,hk',_,hc,_,_,_,⟨V⟩,_,hv⟩ := h 1 zero_lt_one 1 zero_lt_one 0
  have hx : x ∈ ({x} : Finset (Point n)) := by simp
  obtain ⟨hone,hzero⟩ := (hv V).2 x hx
  have he := V.total_helmholtz x (clearance_in_exterior hc hx)
  have hz : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  apply (pow_ne_zero 2 hz)
  simpa [HelmholtzOperator,laplacian,hzero,hone,hk'] using he

#print axioms independent_classical
#print axioms prescribed_first
#print axioms independent_iff
#print axioms permuted
#print axioms algebraic_tests
#print axioms impossible_second

end A1Quant
end
