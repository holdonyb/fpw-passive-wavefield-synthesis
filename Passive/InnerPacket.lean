import Passive.InnerWitness

/-! Comparison of two scattering experiments on the same inner configuration. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Cavity
open Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

variable {A : Rig n} {b ε : ℝ} {d : Point n} {K U L : Set (Point n)}
variable {F v : Point n → ℂ} {W : Beam A k} {m : ℕ}

def within (P : WavePacket n) (W : Beam A k) (x : Point n) : ℂ :=
  Runge.packet P k x + W.f x

lemma within_regular (P : WavePacket n) (W : Beam A k) {x : Point n} (hx : x ∈ A.zone) :
    Regular k (within P W) x := by
  have h : Regular k (Runge.packet P k) x :=
    ⟨(contDiff_infty.mpr (Runge.packet_contDiff P k)).contDiffAt,
      Runge.packet_pde P k A.zone x hx⟩
  exact h.add (W.smooth x hx)

lemma within_smooth (P : WavePacket n) (W : Beam A k) {q : ℕ∞ω} (hq : q ≤ ∞) :
    ContDiffOn ℝ q (within P W) A.zone := fun _ hx =>
  ((within_regular P W hx).smooth.of_le hq).contDiffWithinAt

def packetEdge (A : Rig n) (P : WavePacket n) (k : ℝ) : A.Input :=
  fun i => ⟨fun u => -Runge.packet P k (rim (A.b i) u.val),
    (((Runge.packet_contDiff P k 0).continuous.comp
      (rimCont (A.b i))).comp continuous_subtype_val).neg⟩

def scattered (A : Rig n) (hn : 2 ≤ n) (hk : 0 < k) (P : WavePacket n) : Beam A k :=
  lift A hn hk (packetEdge A P k)

lemma scat_edge (hn : 2 ≤ n) (hk : 0 < k) (P : WavePacket n) :
    Cancels (Runge.packet P k) (scattered A hn hk P) := by
  intro i u
  unfold scattered
  rw [lift_edge]
  rfl

lemma packet_close (hn : 2 ≤ n) (hk : 0 < k) (hK : IsCompact K) (hz : K ⊆ A.zone)
    (hL : K ⊆ L) (hf : Fits A L) (hF : Cancels F W) :
    ∃ M : ℝ, 0 < M ∧ ∀ e : ℝ, 0 < e → ∀ P : WavePacket n,
      (∀ x ∈ L, ‖Runge.packet P k x - F x‖ ≤ e) → ∀ x ∈ K,
        ‖within P (scattered A hn hk P) x - (F x + W.f x)‖ ≤ M*e := by
  obtain ⟨M,hM,h⟩ := compact_bound A hn hk hK hz
  refine ⟨1+M,by positivity,fun e he P hp x hx => ?_⟩
  have hb : ‖packetEdge A P k - W.edge‖ ≤ e := by
    apply A.inputBound he.le
    intro i u
    change ‖-Runge.packet P k (rim (A.b i) u.val) - W.edge i u‖ ≤ e
    rw [hF,neg_sub_neg,norm_sub_rev]
    exact hp _ (hf _ _)
  have heq := trace_unique A hn hk (lift A hn hk W.edge) W (lift_edge _ _ _ _) (hz hx)
  unfold within scattered
  rw [add_sub_add_comm,add_mul,one_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add (hp x (hL hx))
  rw [← heq]
  exact (h x hx _ _).trans (mul_le_mul_of_nonneg_left hb hM.le)
end Cavity
end Passive
end
