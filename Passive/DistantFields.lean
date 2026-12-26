import Passive.FixedDriver

/-! Hold the accuracy and the response bound fixed, and then place the outer array arbitrarily far away. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Cavity
open Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

variable {d : Point n} {K : Set (Point n)} {ε : ℝ}

/-- Freeze the desired accuracy before choosing the separation distance.
The cost is independent of this distance. -/
theorem reach_wave (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hK : IsCompact K) (P : WavePacket n) (he : 0 < ε) :
    ∃ H : Point n → ℂ, Reach k d H ∧ ∀ x ∈ K,
      ‖planeWave k d x + H x - (P.output k d 0).value x‖ ≤ ε := by
  obtain ⟨R⟩ := exists_radial hn hk
  obtain ⟨S⟩ := exists_sphere hn
  have est : Estimates R S d :=
    ⟨optics_bound hn hk R S, fun {window tol} hWindow hTol =>
      optics_focus (B := window) (η := tol) hn hk R S hd hWindow hTol⟩
  let η := ε / ((P.count:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  choose H hr hH using fun j => profile_lift (K := K) (a := P.direction j)
    (fun _ h => exists_profile hn hk hd (P.unit j) hK h)
    (fun {_} U {_} hβ => weak_raw hn hk R S hd est U hβ) (P.amplitude j) hη
  refine ⟨_,Reach.sum Finset.univ H (fun i _ => hr i),fun x hx => ?_⟩
  simp only [WavePacket.output,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hH i x hx)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq
    (mul_div_cancel₀ _ (by positivity : (P.count:ℝ)+1 ≠ 0))

def Distant (k : ℝ) (d : Point n) (K : Set (Point n)) (F : Point n → ℂ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℝ, 0 < N ∧ ∀ s : ℝ, 0 < s →
    ∃ (T : Rig n) (Q : Driver T k), T.Remote s ∧ Q.Exact ∧ Q.Cost s N ∧
      ∀ x ∈ K, ‖planeWave k d x + (Q.lift (T.input k d)).f x - F x‖ ≤ e

theorem distant_of_packets (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hK : IsCompact K) {F : Point n → ℂ}
    (hf : ∀ e : ℝ, 0 < e → ∃ P : WavePacket n, ∀ x ∈ K,
      ‖(P.output k d 0).value x - F x‖ ≤ e) :
    Distant k d K F := by
  obtain ⟨B,_,hb⟩ := ebound hK
  intro e he
  have ht : 0 < e/3 := by positivity
  obtain ⟨P,hP⟩ := hf _ ht
  obtain ⟨H,⟨c,h⟩,hH⟩ := reach_wave hn hk hd hK P ht
  refine ⟨Real.exp c + e/3,by positivity,fun s hs => ?_⟩
  obtain ⟨T,Q,hr,hq,hc,hw⟩ := h.lift (max s B) _ (lt_of_lt_of_le hs (le_max_left _ _)) ht
  refine ⟨T,Q,fun i => lt_of_le_of_lt (add_le_add_left (le_max_left _ _) _) (hr i),hq,?_,?_⟩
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

lemma local_packets (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (T : HelmholtzTarget n 2 k) :
    ∃ L : Set (Point n), IsCompact L ∧ T.carrier ⊆ interior L ∧
      ∀ e : ℝ, 0 < e → ∃ P : WavePacket n, ∀ x ∈ L, ‖(P.output k d 0).value x - T.field x‖ ≤ e := by
  obtain ⟨F⟩ := Runge.exists_cutoff T
  let j : Fin n := ⟨0,by omega⟩
  obtain ⟨δ,hδ,hv⟩ := Runge.visible_collar T.carrier_compact
    T.complement_connected.isPreconnected j (Runge.operator_compact k F.compact) F.disjoint
  let c := cthickening δ T.carrier
  have hc : IsCompact c := T.carrier_compact.cthickening
  have hsub : T.carrier ⊆ interior c :=
    (self_subset_thickening hδ _).trans
      (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)
  let U := interior c ∩ interior {x | F.field x = T.field x}
  have hTU : T.carrier ⊆ U := fun x hx => ⟨hsub hx,mem_interior_iff_mem_nhds.mpr (F.near x hx)⟩
  obtain ⟨ρ,hρ,H⟩ := T.carrier_compact.exists_cthickening_subset_open
    (isOpen_interior.inter isOpen_interior) hTU
  refine ⟨cthickening ρ T.carrier,T.carrier_compact.cthickening,?_,fun e he => ?_⟩
  · exact (self_subset_thickening hρ _).trans
      (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)
  letI := isCompact_iff_compactSpace.mp hc
  obtain ⟨P,hP⟩ := Runge.packet_values c hk F.two F.compact hv he
  refine ⟨Runge.withIncident P ⟨d,hd⟩,fun x hx => ?_⟩
  have hx' := interior_subset (H hx).2
  change F.field x = T.field x at hx'
  rw [Runge.withIncident_eq P k ⟨d,hd⟩,← hx']
  exact (hP x (interior_subset (H hx).1)).le

theorem local_distant (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (T : HelmholtzTarget n 2 k) :
    ∃ L : Set (Point n), IsCompact L ∧ T.carrier ⊆ interior L ∧ Distant k d L T.field := by
  obtain ⟨L,hL,hi,h⟩ := local_packets hn hk hd T
  exact ⟨L,hL,hi,distant_of_packets hn hk hd hL h⟩
end Cavity
end Passive
end
