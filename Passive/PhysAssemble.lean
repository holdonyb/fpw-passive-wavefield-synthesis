import Passive.PhysAttain

/-! From weak responses to a finite array approximating a given wave packet. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

variable {d : Point n}

theorem profile_lift {K : Set (Point n)} {a : Point n}
    (hp : ∀ ε : ℝ, 0 < ε → Nonempty (Profile k d a K ε))
    (hw : ∀ {ε : ℝ} (P : Profile k d a K ε) {β : ℂ}, β ≠ 0 →
      Weak k d (fun x => β * P.H x)) (β : ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ H : Point n → ℂ, Reach k d H ∧ ∀ x ∈ K, ‖H x - β * planeWave k a x‖ ≤ η := by
  by_cases hb : β = 0
  · exact ⟨_,reachZero k d,fun x _ => by simpa [hb] using hη.le⟩
  have hn := norm_pos_iff.mpr hb
  obtain ⟨P⟩ := hp _ (div_pos hη hn)
  have hD : Tendsto P.H (infinityE n) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨B,hB⟩ := P.decay ε hε
    exact farCriterion.mpr ⟨B,fun x hx => by simpa using hB x hx⟩
  refine ⟨_,(hw P hb).reach (by simpa using hD.const_mul β),fun x hx => ?_⟩
  rw [← mul_sub,norm_mul]
  exact (lt_div_iff₀' hn).mp (P.close _ hx) |>.le

theorem assemble (hp : ∀ {a : Point n} {K : Set (Point n)} {ε : ℝ},
    dot a a = 1 → IsCompact K → 0 < ε → Nonempty (Profile k d a K ε))
    (hw : ∀ {a : Point n} {K : Set (Point n)} {ε : ℝ} (P : Profile k d a K ε)
      {β : ℂ}, β ≠ 0 → Weak k d (fun x => β * P.H x))
    (W : WavePacket n) (B e : ℝ) (hB : 0 < B) (he : 0 < e) :
    ∃ (A : Rig n) (L : Driver A k), A.Remote B ∧ L.Exact ∧
      L.Realizes d (fun x => ∑ j, W.amplitude j * planeWave k (W.direction j) x) B e := by
  let η := (e/2)/((W.count:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  choose H hr hH using fun j => profile_lift (K := region n B) (a := W.direction j)
    (fun _ h => hp (W.unit j) (regcompact n B) h) (fun P => hw P) (W.amplitude j) hη
  obtain ⟨A,L,ha,eq,hu⟩ := (Reach.sum Finset.univ H (fun i _ => hr i)).response hB (half_pos he)
  refine ⟨A,L,ha,eq,fun x hx => ?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ j, H j x) _).trans
  apply le_of_le_of_eq (b := e/2+e/2) _ (add_halves e)
  refine add_le_add (hu x hx) ?_
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hH i x hx)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq
    (mul_div_cancel₀ _ (by positivity : (W.count:ℝ)+1 ≠ 0))

end Layer
end Physical
end Passive
end
