import Passive.Variation

/-! Finite-dimensional right inverse and simultaneous jet control on a common collar. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Move
open Physical Physical.Layer
open Cavity
variable {n : ℕ} {k : ℝ}

variable {K : Set (Point n)} {S : Finset (Point n)} {d : Point n} {u : Point n → ℂ}

theorem vary_samples (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1) (hK : Shape K)
    (hu : Germ k K u) (hS : (S : Set (Point n)) ⊆ K) (m : ℕ) :
    ∃ F : (space k K S m hS) → Point n → ℂ, Variation k d K F ∧
      F 0 = u ∧ ∀ y, sample S m (F y) = sample S m u + y.val := by
  let E := space k K S m hS
  let ι := Fin (Module.finrank ℝ E)
  let b := Module.finBasis ℝ E
  have ht (i : ι) : ∃ v, Germ k K v ∧ sample S m v = (b i).val := (b i).property
  choose v hv he using ht
  let G := fun (i : ι) (t : E) (x : Point n) => ((b.coord i t : ℝ):ℂ) * v i x
  have hg (i) : Variation k d K (G i) :=
    Variation.mul hn hk hd hK (hv i) (b.coord i).continuous_of_finiteDimensional
  have hf := Variation.sum hn hk Finset.univ G (fun i _ => hg i)
  refine ⟨_,(Variation.fixed hn hk hd hK hu).add hn hk hf,?_,?_⟩
  · funext x
    simp [G]
  intro y
  rw [sample_add hS hu (hf.germ y),sample_sum hS m _ (fun i => G i y) (fun i => (hg i).germ y)]
  congr 1
  have hrepr := congrArg E.subtype (b.sum_repr y)
  rw [map_sum] at hrepr
  apply Eq.trans _ hrepr
  apply Finset.sum_congr rfl
  intro i _
  unfold G
  rw [sample_mul hS (hv i),he,Module.Basis.coord_apply,map_smul]
  rfl

variable {U : Set (Point n)} {ε : ℝ}

lemma control (hn : 2 ≤ n) (hk : 0 < k) (m : ℕ) (hK : IsCompact K)
    (ho : IsOpen U) (hs : K ⊆ U) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f g : Point n → ℂ, (∀ x ∈ U, Regular k f x) →
      (∀ x ∈ U, Regular k g x) → (∀ x ∈ U, ‖f x - g x‖ < δ) →
      CmError K (⟨f⟩ : JetField n m) ⟨g⟩ ε := by
  obtain ⟨δ,hδ,h⟩ := Conservation.interior_control hn hk m hK ho hs he
  refine ⟨δ,hδ,fun f g hf hg => h _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun _ hx => (Conservation.Outer.twice (hf _ hx)).contDiffWithinAt
  · exact fun _ hx => ((hf _ hx).smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  · exact fun _ hx => (hf _ hx).pde
  · exact fun _ hx => (Conservation.Outer.twice (hg _ hx)).contDiffWithinAt
  · exact fun _ hx => ((hg _ hx).smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  exact fun _ hx => (hg _ hx).pde

lemma collar (hK : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ J, IsCompact J ∧ K ⊆ interior J ∧ J ⊆ U := by
  obtain ⟨r,hr,ht⟩ := hK.exists_cthickening_subset_open ho hs
  exact ⟨_,hK.cthickening,(self_subset_thickening hr _).trans
    (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening),ht⟩

theorem Variation.near_zero {E : Type} [NormedAddCommGroup E] {F : E → Point n → ℂ}
    (hn : 2 ≤ n) (hk : 0 < k) (m : ℕ) (hK : IsCompact K)
    (h : Variation k d K F) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ closedBall (0:E) r,
      CmError K (⟨F y⟩ : JetField n m) ⟨F 0⟩ ε := by
  obtain ⟨U,ho,hs,hf⟩ := h.regular
  obtain ⟨J,hj,hi,hJ⟩ := collar hK ho hs
  obtain ⟨δ,hδ,hc⟩ := control hn hk m hK isOpen_interior hi he
  have ht : ∀ᶠ y in 𝓝 (0:E), ∀ x ∈ J, ‖F y x - F 0 x‖ ≤ δ/2 := by
    apply on_compact hj
    intro x hx
    have hh := hf 0 x (hJ hx)
    exact close_pair hh.2.tendsto (hh.1.smooth.continuousAt.tendsto.comp
      (continuous_snd.continuousAt (x := ((0:E),x)))) (half_pos hδ)
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp ht
  have hz (t) (x) (hx : x ∈ interior J) := (hf t x (hJ (interior_subset hx))).1
  exact ⟨r,hr,fun _ hy => hc _ _ (hz _) (hz _)
    (fun _ hx => (hu hy _ (interior_subset hx)).trans_lt (half_lt_self hδ))⟩
end Move
end Passive
end
