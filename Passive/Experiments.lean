import Passive.SampleSection
import Passive.CommonAdditions

/-! Exact experiments with a continuous finite list of observations. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Move
open Physical Physical.Layer
open Cavity
variable {n : ℕ} {k : ℝ}

open Equal
variable {K : Set (Point n)} {d : Point n} {a b R : ℝ} {q : ℕ}
  {u : Point n → ℂ}

/-- Both gap inequalities are strict. A separate lower bound on the number
of balls allows one to rule out any use of the empty configuration. -/
def Geometry (k : ℝ) (d : Point n) (K : Set (Point n)) (q : ℕ) (a b R : ℝ)
    (P : ExternalDirichletProblem n) :=
  P.k = k ∧ P.direction = d ∧ P.configuration.clearance K b ∧
    q ≤ P.configuration.balls.length ∧ SameRadius P.configuration a ∧
    Separated P.configuration R

def Actual (k : ℝ) (d : Point n) (K : Set (Point n)) (q : ℕ) (a b R : ℝ)
    (u : Point n → ℂ) : Prop :=
  ∃ (P : ExternalDirichletProblem n) (V : ScatteringSolution P),
    Geometry k d K q a b R P ∧ V.total = u

lemma actual_driver {D : Rig n} {B : ℝ} (hk : 0 < k) (hd : dot d d = 1)
    (P : Driver D k) (hp : P.Exact) (hb : 0 < b) (hK : ∀ x ∈ K, euclidean x + b ≤ B)
    (h : Spaced D a B) (hr : D.Remote B) (hR : R ≤ B) (hq : q ≤ Fintype.card D.J) :
    Actual k d K q a b R (Finish.total P d) := by
  refine ⟨Finish.problem D hk hd,Finish.solution P hk hd hp,
    ⟨rfl,rfl,Finish.clearance hb hK hr,?_,h.1.to_config,(h.mono hR).separated⟩,rfl⟩
  change q ≤ D.config.balls.length
  simpa [Rig.config] using hq

lemma Actual.germ (hn : 2 ≤ n) (h : Actual k d K q a b R u) :
    Germ k K u := by
  obtain ⟨P,V,⟨rfl,_,hc,_⟩,rfl⟩ := h
  refine ⟨_,exterior_open P.configuration,clearance_in_exterior hc,fun x hx => ?_⟩
  exact ⟨(exterior_smooth hn V).1.contDiffAt ((exterior_open _).mem_nhds hx),V.total_helmholtz x hx⟩

variable {X : Type} [TopologicalSpace X] {S : Finset (Point n)}
  {A : X → Rig n} {P : ∀ t, Driver (A t) k} {B M : ℝ}

theorem continuous_samples (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hK : IsCompact K) (hS : (S : Set (Point n)) ⊆ K) (m : ℕ)
    (hF : Family P) (hM : 0 ≤ M) (hc : ∀ t, (P t).Cost B M)
    (hB : K ⊆ interior (region n B)) (hr : ∀ t, (A t).Remote B) :
    Continuous (fun t => sample S m (Finish.total (P t) d)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨δ,hδ,hu⟩ := control hn hk m hK isOpen_interior hB (half_pos he)
  have hv (s : X) (x : Point n) (hx : x ∈ interior (region n B)) :
      Regular k (Finish.total (P s) d) x :=
    Finish.total_regular (P s) hd ((A s).controls (hr s) (interior_subset hx))
  filter_upwards [hF.movable.uniform hn hk P hM hF.exact hc hr d t hδ] with s hs
  rw [dist_eq_norm]
  exact (sample_le hS (hu _ _ (hv s) (hv t)
    (fun x hx => hs x (interior_subset hx)))).trans_lt (half_lt_self he)

lemma drop_input [CompactSpace X] {F : X → Point n → ℂ} (hn : 2 ≤ n) (hk : 0 < k)
    (hd : dot d d = 1) (hK : IsCompact K) (h : Nearby k d K F) :
    Nearby k d K (fun t x => F t x - planeWave k d x) := by
  obtain ⟨C,_,hc⟩ := ebound hK
  have hi : K ⊆ interior (region n (C+1)) := by
    refine Subset.trans (b := {x | euclidean x < C+1}) (fun x hx => ?_) ?_
    · exact (hc x hx).trans_lt (lt_add_one _)
    exact interior_maximal (fun x hy => show euclidean x ≤ C+1 from le_of_lt hy) (isOpen_lt econt continuous_const)
  have hp := scaled_wave hn hk hd hd (regcompact n (C+1)) (-1)
    (continuous_const (X := X) (y := (1:ℝ)))
  have hh := h.add hn hk (show Nearby k d K _ from ⟨_,hi,hp⟩)
  simpa only [Complex.ofReal_one,one_mul,neg_mul,sub_eq_add_neg] using hh

theorem physical_family {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    {F : X → Point n → ℂ} {ε : ℝ}
    (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hK : IsCompact K) (hS : (S : Set (Point n)) ⊆ K)
    (h : Variation k d K F) {p : Y → X} (hp : Continuous p)
    (m q : ℕ) (he : 0 < ε) :
    ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → ∀ R : ℝ,
      ∃ G : Y → Point n → ℂ, Continuous (fun t => sample S m (G t)) ∧
        ∀ t, Actual k d K q a b R (G t) ∧
          CmError K (⟨G t⟩ : JetField n m) ⟨F (p t)⟩ ε := by
  obtain ⟨U,ho,hs,hf⟩ := h.regular
  obtain ⟨L,hi,hL⟩ := drop_input hn hk hd hK (h.approx p hp)
  obtain ⟨J,hj,hKJ,hJ⟩ := collar hK (ho.inter isOpen_interior) (subset_inter hs hi)
  obtain ⟨δ,hδ,hc⟩ := control hn hk m hK isOpen_interior hKJ he
  let η := δ/3
  have hη : 0 < η := by unfold η; positivity
  intro a ha b hb R
  obtain ⟨H,hH,hw⟩ := hL a ha η hη
  obtain ⟨c,hu⟩ := hH.pad hn hk ha
  obtain ⟨C,hC,hj'⟩ := ebound hj
  let B := max (C+b) R
  have ht : C+b ≤ B := le_max_left _ _
  obtain ⟨A,P,hP,hA⟩ := (hu q).lift η hη B (by linarith)
  have hx (x) (h : x ∈ J) : euclidean x + b ≤ B := (add_le_add_left (hj' _ h) _).trans ht
  have hh : J ⊆ region n B :=
    fun x h => show euclidean x ≤ B from le_trans (le_add_of_nonneg_right hb.le) (hx x h)
  have hM : 0 ≤ Real.exp c - 1 + η :=
    add_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hu q).budget)) hη.le
  refine ⟨fun t => Finish.total (P t) d,continuous_samples hn hk hd hK hS m hP hM
    (fun t => (hA t).2.2.2.1) (hKJ.trans (interior_mono hh)) (fun t => (hA t).2.1),?_⟩
  intro t
  obtain ⟨hg,hr,hq,_,ht⟩ := hA t
  have hz : J ⊆ (A t).zone := hh.trans ((A t).controls hr)
  refine ⟨actual_driver hk hd _ (hP.exact t) hb
      (fun x h => hx x (interior_subset (hKJ h))) hg hr (le_max_right _ _) hq,
    hc _ _ (fun _ h => Finish.total_regular _ hd (hz (interior_subset h)))
      (fun _ h => (hf _ _ (hJ (interior_subset h)).1).1) ?_⟩
  intro x h
  have hy := interior_subset h
  change ‖Finish.total (P t) d x - F (p t) x‖ < δ
  rw [Finish.exterior_eq (P t) d (hz hy),add_comm,← sub_sub_eq_add_sub]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (H t x) _).trans_lt
    ((add_le_add (ht x (hh hy)) (hw t x (interior_subset (hJ hy).2))).trans_lt
      (show η+η < δ by unfold η; linarith))
end Move
end Passive
end
