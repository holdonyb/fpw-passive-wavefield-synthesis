import Passive.PhaseControl

/-! A common neighborhood supports uniform value approximation for finite affine families. -/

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
  {F G : X → Point n → ℂ}

def Nearby (k : ℝ) (d : Point n) (K : Set (Point n)) (F : X → Point n → ℂ) :=
  ∃ L, K ⊆ interior L ∧ Approx k d L F

lemma Approx.mono {L : Set (Point n)} (h : Approx k d L F) (hs : K ⊆ L) :
    Approx k d K F := by
  intro ρ hρ e he
  obtain ⟨H,hH,hc⟩ := h ρ hρ e he
  exact ⟨H,hH,fun t x hx => hc _ x (hs hx)⟩

lemma Nearby.add (hn : 2 ≤ n) (hk : 0 < k)
    (h : Nearby k d K F) (g : Nearby k d K G) :
    Nearby k d K (fun t x => F t x + G t x) := by
  obtain ⟨L,hl,h⟩ := h
  obtain ⟨M,hm,g⟩ := g
  refine ⟨L ∩ M,by rw [interior_inter]; exact subset_inter hl hm,
    (h.mono inter_subset_left).add hn hk (g.mono inter_subset_right)⟩

lemma Nearby.zero (hn : 2 ≤ n) (hk : 0 < k) (d : Point n) (K : Set (Point n)) :
    Nearby k d K (fun (_ : X) _ => 0) :=
  ⟨univ,by simp,fun ρ _ e he => ⟨_,mobile_const (X := X) hn hk (Size.zero_achievable ρ k d),
    fun _ _ _ => by simpa using he.le⟩⟩

lemma Nearby.sum (hn : 2 ≤ n) (hk : 0 < k) {ι : Type}
    (S : Finset ι) (V : ι → X → Point n → ℂ)
    (h : ∀ i ∈ S, Nearby k d K (V i)) :
    Nearby k d K (fun t x => ∑ i ∈ S, V i t x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Nearby.zero (X := X) hn hk d K
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hn hk
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Nearby.scaled [CompactSpace X] (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (T : HelmholtzTarget n 2 k) {f : X → ℝ} (hf : Continuous f) :
    Nearby k d T.carrier (fun t x => (f t:ℂ) * T.field x) := by
  obtain ⟨L,hl,hi,hp⟩ := local_packets hn hk hd T
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨L,hi,fun ρ hρ e he => ?_⟩
  let η := (e/2)/(|C|+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨P,hq⟩ := hp η hη
  obtain ⟨Q,hQ⟩ := packet_form P k hd
  rw [← hQ] at hq
  obtain ⟨H,hH,hv⟩ := scaled_packet hn hk hd hl Q hf ρ hρ _ (half_pos he)
  refine ⟨H,hH,fun t x hx => ?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((f t:ℂ) * Runge.packet Q k x) _).trans
  rw [← mul_sub,norm_mul,Complex.norm_real]
  have ht : ‖f t‖ ≤ |C|+1 :=
    (hC t (mem_univ _)).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hh := mul_le_mul ht (hq x hx) (norm_nonneg _) (by positivity)
  rw [show (|C|+1)*η = e/2 from mul_div_cancel₀ _ (by positivity)] at hh
  exact (add_le_add (hv t x hx) hh).trans_eq (add_halves _)
end Move
end Passive
end
