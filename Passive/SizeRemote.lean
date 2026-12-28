import Passive.SizeBudget

/-! The nonzero patch multiplier transfers a fixed-size profile to any plane wave on a compact set. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Size
open Physical Physical.Layer
open Cavity Conservation Conservation.Outer Boundary Sharp Closure Equal
variable {n : ℕ} {k : ℝ}

open Physical.Beam
variable {ρ : ℝ}
variable {d a : Point n} {K : Set (Point n)} {ε : ℝ}

theorem lift_plane (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1) (hr : 0 < ρ) (ha : dot a a = 1)
    (hK : IsCompact K) (β : ℂ) (he : 0 < ε) :
    ∃ H : Point n → ℂ, Achievable ρ k d H ∧ ∀ x ∈ K, ‖H x - β * planeWave k a x‖ ≤ ε := by
  by_cases hb : β = 0
  · exact ⟨_,zero_achievable ρ k d,fun x _ => by simpa [hb] using he.le⟩
  obtain ⟨R⟩ := exists_radial hn hk
  obtain ⟨b,F,hF⟩ := sensor_exists R hn hk hd (A := singleBall (refBall n hr))
    (by simp [Rig.config,singleBall])
  obtain ⟨Q,hQ,γ,hγ,hclose⟩ := screen_target F hF.active hn hk hd ha hK hb he
  have hw := rigid_layer hn hk hr (d := d) hF hQ hγ
  exact ⟨_,hw.reach (by simpa using (screened_decay F hn hk hQ).const_mul γ),hclose⟩

theorem approximate_sum (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1) (hr : 0 < ρ)
    (hK : IsCompact K) (P : WavePacket n) (he : 0 < ε) :
    ∃ H : Point n → ℂ, Achievable ρ k d H ∧ ∀ x ∈ K,
      ‖planeWave k d x + H x - (P.output k d 0).value x‖ ≤ ε := by
  let η := ε / ((P.count:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  choose H ht hH using fun j => lift_plane hn hk hd hr (P.unit j) hK (P.amplitude j) hη
  refine ⟨_,Achievable.sum Finset.univ H (fun i _ => ht i),fun x hx => ?_⟩
  simp only [WavePacket.output,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hH i x hx)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq
    (mul_div_cancel₀ _ (by positivity : (P.count:ℝ)+1 ≠ 0))

def RemoteCommon (k : ℝ) (d : Point n) (K : Set (Point n)) (F : Point n → ℂ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ e : ℝ, 0 < e → ∃ N : ℝ, 0 < N ∧ ∀ s : ℝ, 0 < s →
    ∃ (T : Rig n) (Q : Driver T k), Spaced T a s ∧ T.Remote s ∧ Q.Exact ∧ Q.Cost s N ∧
      ∀ x ∈ K, ‖planeWave k d x + (Q.lift (T.input k d)).f x - F x‖ ≤ e

theorem remote_of_packets (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hK : IsCompact K) {F : Point n → ℂ}
    (hf : ∀ e : ℝ, 0 < e → ∃ P : WavePacket n, ∀ x ∈ K,
      ‖(P.output k d 0).value x - F x‖ ≤ e) :
    RemoteCommon k d K F := by
  obtain ⟨B,_,hb⟩ := ebound hK
  intro a ha e he
  have ht : 0 < e/3 := by positivity
  obtain ⟨P,hP⟩ := hf _ ht
  obtain ⟨H,⟨c,h⟩,hH⟩ := approximate_sum hn hk hd ha hK P ht
  refine ⟨Real.exp c + e/3,by positivity,?_⟩
  intro s hs
  have hg := h.lift _ ht
  obtain ⟨T,Q,ha,hr,hq,hc,hw⟩ := hg (max s B) (lt_of_lt_of_le hs (le_max_left _ _))
  refine ⟨T,Q,ha.mono (le_max_left _ _),fun i => lt_of_le_of_lt (add_le_add_left (le_max_left _ _) _) (hr i),hq,?_,?_⟩
  · intro x hx v w
    exact (hc _ (hx.trans (le_max_left _ _)) v w).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  intro x hx
  have hx' := hw x ((hb x hx).trans (le_max_right s B))
  rw [zero_mul,zero_add] at hx'
  apply (norm_sub_le_norm_sub_add_norm_sub _ (planeWave k d x + H x) _).trans
  rw [add_sub_add_left_eq_sub]
  have hy := norm_sub_le_norm_sub_add_norm_sub (planeWave k d x + H x)
    ((P.output k d 0).value x) (F x)
  linarith [hH x hx,hP x hx]
end Size
end Passive
end
