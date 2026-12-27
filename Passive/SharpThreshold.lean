import Passive.FirstJetGap

/-! First-order sharpness at fixed positive clearance, including the endpoint. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Sharp
open Cavity
open Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open Conservation Conservation.Outer Closure
variable {a b r t : ℝ} {u v : Point n → ℂ} {x y : Point n} {m : ℕ} {K U : Set (Point n)}

variable {p : Ball n}

/-- A single sign profile works for all incident directions and all positive
jet orders. The extra balls can be arbitrarily distant. -/
def Distinguishes (p : Ball n) (k : ℝ) (K : Set (Point n)) (b : ℝ) (v : Point n → ℂ) : Prop :=
  Nonempty (Local k K (singleBall p) v) ∧
  (∀ d : Point n, dot d d = 1 → ∀ (m : ℕ) (s e : ℝ), 0 < e →
    ∃ w : SynthesisWitness n m k d K ⟨v⟩ e b,
      Extends (singleBall p) s w.problem.configuration) ∧
  ∃ e : ℝ, 0 < e ∧ ∀ u : Point n → ℂ, ContDiff ℝ 2 u → HelmholtzEquation k u univ →
    ∀ m : ℕ, 1 ≤ m → ¬ CmError K (⟨u⟩ : JetField n m) ⟨v⟩ e

lemma Distinguishes.gap (h : Distinguishes p k K b v) (hm : 1 ≤ m) :
    ¬ ByPackets k K (⟨v⟩ : JetField n m) := by
  obtain ⟨e,he,hs⟩ := h.2.2
  intro hf
  obtain ⟨P,hP⟩ := hf e he
  exact hs _ (Runge.packet_contDiff P k 2) (Runge.packet_pde P k univ) m hm hP

lemma Distinguishes.actual (h : Distinguishes p k K b v) {d : Point n} (hd : dot d d = 1)
    (m : ℕ) : AtClearance k d K (⟨v⟩ : JetField n m) b := by
  intro e he
  obtain ⟨w,_⟩ := h.2.1 d hd m 0 e he
  exact ⟨w⟩

lemma standing_witness (R : Radial n k) (hn : 2 ≤ n) (hk : 0 < k) (hK : IsCompact K)
    (ha : Permitted K b (singleBall p)) (ht : ∀ z ∈ filled K, euclidean z ≤ t)
    (hr : ∀ z ∈ K, euclidean (z-p.center) ≤ r)
    (h₁ : k * t < Real.pi / 2) (h₂ : k^2 * r^(n-1) * r * r < p.radius^(n-1)) :
    Distinguishes p k K b (standing R p) := by
  refine ⟨⟨standing_local R K p⟩,fun _ hd m s _ he =>
    realize_local hn hk hd m hK ha (standing_local R K p) s he,?_⟩
  have hc : p.center ∈ filled K := by
    apply ha.2 ()
    change euclidean (p.center - p.center) ≤ p.radius
    rw [sub_self,ezero]
    exact p.radius_pos.le
  have hz : K ⊆ (singleBall p).zone :=
    (singleBall p).exteriorConfig ▸ clearance_in_exterior ha.1
  have hp (z : Point n) (h : z ∈ K) :=
    standing_positive R hn hk h₂ (x := z) ⟨hz h (),hr z h⟩
  exact growth_gap hn hk hK hc ht h₁
    (fun z h => (twice (standing_regular R (hz h))).of_le (by norm_num))
    (fun z h => (hp z h).1) (fun z h => (hp z h).2)

open scoped ComplexConjugate

lemma standing_real (R : Radial n k) (p : Ball n) (x : Point n) :
    (standing R p x).im = 0 := by
  have ht (z w : ℂ) : conj (Closure.twist z w) = -Closure.twist z w := by
    simp only [Closure.twist,map_sub,map_mul,starRingEnd_self_apply]
    ring
  rw [← Complex.conj_eq_iff_im,standing,combo_eval,map_mul,map_inv₀,ht,ht,inv_neg,neg_mul_neg]

/-- Every permitted ball gives strict separation for *all* sufficiently small
positive frequencies. The threshold may depend on the ball and the set. -/
theorem any_room_real (hn : 2 ≤ n) (hK : IsCompact K) (ha : Permitted K b (singleBall p)) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), ∃ v : Point n → ℂ, (∀ x, (v x).im = 0) ∧ Distinguishes p k K b v := by
  obtain ⟨t,_,ht⟩ := ebound (compact_filled hn hK)
  obtain ⟨r,_,hr⟩ := ebound (hK.image (f := fun z => z-p.center)
    (continuous_id.sub continuous_const))
  have h₁ : ∀ᶠ k in 𝓝[>] (0:ℝ), k*t < Real.pi / 2 := by
    have hh : Continuous (fun k : ℝ => k*t) := by fun_prop
    exact (hh.continuousAt.eventually
      (gt_mem_nhds (show (0:ℝ)*t < Real.pi/2 by simpa using half_pos Real.pi_pos))).filter_mono
        nhdsWithin_le_nhds
  have h₂ : ∀ᶠ k in 𝓝[>] (0:ℝ), k^2 * r^(n-1) * r * r < p.radius^(n-1) := by
    have hh : Continuous (fun k : ℝ => k^2 * r^(n-1) * r * r) := by fun_prop
    exact (hh.continuousAt.eventually (gt_mem_nhds
      (show (0:ℝ)^2 * r^(n-1) * r * r < p.radius^(n-1) by
        simpa using pow_pos p.radius_pos (n-1)))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,h₁,h₂] with k hk h₁' h₂'
  exact ⟨_,standing_real _ p,standing_witness (RadialKernel.build hn hk) hn hk hK ha ht
    (fun z hz => hr _ (mem_image_of_mem _ hz)) h₁' h₂'⟩

theorem any_room (hn : 2 ≤ n) (hK : IsCompact K) (ha : Permitted K b (singleBall p)) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), ∃ v, Distinguishes p k K b v := by
  filter_upwards [any_room_real hn hK ha] with k h
  obtain ⟨v,_,hv⟩ := h
  exact ⟨v,hv⟩

def Same (k : ℝ) (d : Point n) (K : Set (Point n)) (b : ℝ) (m : ℕ) : Prop :=
  ∀ g : JetField n m, AtClearance k d K g b ↔ ByPackets k K g

theorem low_frequency_iff (hn : 2 ≤ n) (hK : IsCompact K) (hb : 0 < b) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ d : Point n, dot d d = 1 → ∀ m : ℕ, 1 ≤ m →
      (Same k d K b m ↔ Blocked K b) := by
  by_cases h : Blocked K b
  · filter_upwards [self_mem_nhdsWithin] with k hk d hd m _hm
    exact iff_of_true (fun _ => free_when_blocked hn hk hd hK hb h) h
  obtain ⟨p,hp⟩ := room_for_ball hK hb h
  filter_upwards [any_room hn hK hp] with k hw d hd m hm
  obtain ⟨v,hv⟩ := hw
  exact iff_of_false (fun hf => hv.gap hm ((hf _).mp (hv.actual hd m))) h

/-- Sharp, with equality, for the reduction required to hold at every
frequency. Even testing a single positive order and one direction suffices. -/
theorem universal_iff (hn : 2 ≤ n) (hK : IsCompact K) (hb : 0 < b)
    {d : Point n} (hd : dot d d = 1) (hm : 1 ≤ m) :
    (∀ k : ℝ, 0 < k → Same k d K b m) ↔ Blocked K b := by
  refine ⟨fun h => ?_,fun h _ hk _ => free_when_blocked hn hk hd hK hb h⟩
  obtain ⟨k,hk,hs⟩ := ((show ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k from self_mem_nhdsWithin).and
    (low_frequency_iff hn hK hb)).exists
  exact (hs d hd m hm).mp (h k hk)

theorem sharp_threshold (hn : 2 ≤ n) (hK : IsCompact K) (hb : 0 < b) :
    (∀ k : ℝ, 0 < k → ∀ d : Point n, dot d d = 1 → ∀ m : ℕ, Same k d K b m) ↔
    Blocked K b := by
  refine ⟨fun h => ?_,fun h _ hk _ hd _ _ => free_when_blocked hn hk hd hK hb h⟩
  let d := Interior.axis hn
  exact (universal_iff hn hK hb d.property le_rfl).mp (fun k hk => h k hk _ d.property _)
end Sharp
end Passive
end
