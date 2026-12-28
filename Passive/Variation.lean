import Passive.FamilyRunge
import Passive.CompatibleJets

/-! Continuous local solutions with a common approximation on every compact parameter set. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Move
open Physical Physical.Layer
open Cavity
variable {n : ℕ} {k : ℝ}

variable {X : Type} [TopologicalSpace X] {d : Point n} {K : Set (Point n)}
  {u : Point n → ℂ} {F G : X → Point n → ℂ}

structure Shape (K : Set (Point n)) : Prop where
  inhabited : K.Nonempty
  compact : IsCompact K
  connected : IsConnected Kᶜ

structure Variation (k : ℝ) (d : Point n) (K : Set (Point n))
    (F : X → Point n → ℂ) : Prop where
  regular : ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ t x, x ∈ U →
    Regular k (F t) x ∧ ContinuousAt (Function.uncurry F) (t,x)
  approx : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (p : Y → X),
    Continuous p → Nearby k d K (fun y => F (p y))

lemma Variation.germ (h : Variation k d K F) (t : X) : Germ k K (F t) := by
  obtain ⟨U,ho,hs,hf⟩ := h.regular
  exact ⟨U,ho,hs,fun _ hx => (hf t _ hx).1⟩

lemma Variation.zero (hn : 2 ≤ n) (hk : 0 < k) (d : Point n) (K : Set (Point n)) :
    Variation k d K (fun (_ : X) _ => 0) := by
  refine ⟨⟨univ,isOpen_univ,subset_univ _,fun _ _ _ => ⟨zeroReg,continuousAt_const⟩⟩,?_⟩
  intro _ _ _ _ _
  exact Nearby.zero hn hk d K

lemma Variation.add (hn : 2 ≤ n) (hk : 0 < k)
    (h : Variation k d K F) (g : Variation k d K G) :
    Variation k d K (fun t x => F t x + G t x) := by
  obtain ⟨U,ho,hs,hf⟩ := h.regular
  obtain ⟨V,hp,ht,hg⟩ := g.regular
  refine ⟨⟨U ∩ V,ho.inter hp,subset_inter hs ht,?_⟩,?_⟩
  · intro t x hx
    exact ⟨(hf t x hx.1).1.add (hg t x hx.2).1,(hf t x hx.1).2.add (hg t x hx.2).2⟩
  intro Y _ _ p hc
  exact (h.approx p hc).add hn hk (g.approx p hc)

lemma Variation.mul (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hK : Shape K) (hu : Germ k K u) {f : X → ℝ} (hf : Continuous f) :
    Variation k d K (fun t x => (f t:ℂ)*u x) := by
  obtain ⟨U,ho,hs,hu⟩ := hu
  refine ⟨⟨U,ho,hs,?_⟩,?_⟩
  · intro t x hx
    exact ⟨(hu x hx).mul _,(Complex.continuous_ofReal.comp (hf.comp continuous_fst)).continuousAt.mul
      ((hu x hx).smooth.continuousAt.comp (f := Prod.snd) continuous_snd.continuousAt)⟩
  intro Y _ _ p hc
  have ht : ContDiffOn ℝ 2 u U :=
    fun _ hx => (Conservation.Outer.twice (hu _ hx)).contDiffWithinAt
  let T : HelmholtzTarget n 2 k := ⟨K,U,u,hK.inhabited,hK.compact,hs,ho,ht,by simpa using ht,
    hK.connected,fun _ hx => (hu _ hx).pde⟩
  exact Nearby.scaled hn hk hd T (hf.comp hc)

lemma Variation.fixed (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hK : Shape K) (hu : Germ k K u) :
    Variation k d K (fun _ : X => u) := by
  have hv := Variation.mul hn hk hd hK hu (continuous_const (X := X) (y := (1 : ℝ)))
  simpa using hv

lemma Variation.sum (hn : 2 ≤ n) (hk : 0 < k) {ι : Type}
    (s : Finset ι) (V : ι → X → Point n → ℂ)
    (h : ∀ i ∈ s, Variation k d K (V i)) :
    Variation k d K (fun t x => ∑ i ∈ s, V i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Variation.zero (X := X) hn hk d K
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hn hk
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma germ_sum {ι : Type} (s : Finset ι) (V : ι → Point n → ℂ)
    (h : ∀ i, Germ k K (V i)) :
    Germ k K (fun x => ∑ i ∈ s, V i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using germ_zero k K
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma sample_sum {S : Finset (Point n)} (hS : (S : Set (Point n)) ⊆ K)
    (m : ℕ) {ι : Type} (s : Finset ι) (V : ι → Point n → ℂ)
    (h : ∀ i, Germ k K (V i)) :
    sample S m (fun x => ∑ i ∈ s, V i x) = ∑ i ∈ s, sample S m (V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sample_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [sample_add hS (h i) (germ_sum s V h),ih]
end Move
end Passive
end
