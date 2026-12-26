import Passive.InteriorProbe
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}

namespace Layer
namespace Interior
variable {r t s : ℝ} {m : ℕ} {x y u v : Point n}

variable (P : Probe n k)

lemma reproduce (A : WavePacket n) (l : List (Fin n)) (x : Point n) :
    Runge.conv (iteratedDirectionalDerivative l.reverse P.G) (Runge.packet A k) x =
      P.c * iteratedDirectionalDerivative l (Runge.packet A k) x := by
  rw [← Runge.conv_jet l (P.smooth _) P.compact (Runge.packet_contDiff A k _) x,
    ← Runge.averaged_packet A k (P.smooth 0).continuous P.compact, Runge.packet_jet,
    Runge.packet_jet, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Runge.averaged]
  rw [show (∫ y, P.G y * planeWave (-k) (A.direction i) y) = P.c
    from P.mult _ (A.unit i)]
  ring

def mass (a : JetIndex n m) : ℝ :=
  ∫ x, ‖iteratedDirectionalDerivative a.val.reverse P.G x‖

lemma choose_eta (m : ℕ) (hε : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ a : JetIndex n m, mass P a * η < ‖P.c‖ * r := by
  letI := Runge.finite_jet n m
  obtain ⟨M, hM⟩ := Finite.bddAbove_range (mass (m := m) P)
  have hm : 0 < |M| + 1 := by positivity
  have hc := norm_pos_iff.mpr P.nz
  refine ⟨‖P.c‖ * r / (|M|+1), div_pos (mul_pos hc hε) hm, fun a => ?_⟩
  have hle : mass P a < |M|+1 := (hM (mem_range_self a)).trans_lt
    ((le_abs_self M).trans_lt (lt_add_one _))
  exact (mul_lt_mul_of_pos_right hle (div_pos (mul_pos hc hε) hm)).trans_eq
    (mul_div_cancel₀ _ hm.ne')

lemma packet_bound (A B : WavePacket n) (a : JetIndex n m) (x : Point n)
    (he : ∀ y ∈ closedBall (0:Point n) P.R,
      ‖Runge.packet A k (x-y) - Runge.packet B k (x-y)‖ ≤ t) :
    ‖P.c‖ * ‖iteratedDirectionalDerivative a.val (Runge.packet A k) x -
      iteratedDirectionalDerivative a.val (Runge.packet B k) x‖ ≤ mass P a * t := by
  rw [← norm_mul, mul_sub, ← reproduce, ← reproduce]
  refine Runge.conv_error (Runge.jet_cont (P.smooth _) le_rfl)
    (Runge.jet_compact P.compact _) (Runge.packet_contDiff A k 0).continuous
    (Runge.packet_contDiff B k 0).continuous x ?_
  intro y hy
  exact he y (P.supp (Runge.jet_support _ _ hy))

lemma packet_estimate (m : ℕ) (hε : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ A B : WavePacket n, ∀ x : Point n,
      (∀ y ∈ closedBall (0:Point n) P.R,
        ‖Runge.packet A k (x-y) - Runge.packet B k (x-y)‖ ≤ η) →
      ∀ a : JetIndex n m, ‖iteratedDirectionalDerivative a.val (Runge.packet A k) x -
        iteratedDirectionalDerivative a.val (Runge.packet B k) x‖ < r := by
  obtain ⟨η, hη, heta⟩ := choose_eta P m hε
  refine ⟨η, hη, fun A B x h a => ?_⟩
  exact lt_of_mul_lt_mul_left ((packet_bound P A B a x h).trans_lt (heta a))
    (norm_nonneg _)

/-- Connectedness in the ambient product norm. The physical ball is enlarged
separately before applying the approximation theorem. -/
lemma outside_connected (hn : 2 ≤ n) (hr : 0 < r) :
    IsConnected (closedBall (0:Point n) r)ᶜ := by
  have hrank : 1 < Module.rank ℝ (Point n) := by
    rw [← Module.finrank_eq_rank, Module.finrank_pi, Fintype.card_fin]
    exact_mod_cast (show 1 < n by omega)
  let F : ℝ × Point n → Point n := fun p => p.1 • p.2
  have hcon : Continuous F := continuous_fst.smul continuous_snd
  have him : F '' (Ioi r ×ˢ sphere (0:Point n) 1) = (closedBall (0:Point n) r)ᶜ := by
    ext x
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    constructor
    · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
      change r < s at hs
      change y ∈ sphere (0:Point n) 1 at hy
      rw [mem_sphere, dist_zero_right] at hy
      change r < ‖s • y‖
      rwa [norm_smul, hy, mul_one, Real.norm_of_nonneg (hr.trans hs).le]
    · intro hx
      have hpos := hr.trans hx
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, smul_inv_smul₀ hpos.ne' x⟩
      change ‖x‖⁻¹ • x ∈ sphere (0:Point n) 1
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hpos.ne']
  rw [← him]
  exact (isConnected_Ioi.prod (isConnected_sphere hrank _ zero_le_one)).image F
    hcon.continuousOn

/-- Approximate a single solution by a packet, including the incident part. -/
lemma to_packet (hn : 2 ≤ n) (hk : 0 < k) (m : ℕ) (hr : 0 < r)
    {U : Set (Point n)} (hU : IsOpen U) (hsub : closedBall (0:Point n) r ⊆ U)
    (f : Point n → ℂ) (hf₂ : ContDiffOn ℝ 2 f U) (hfm : ContDiffOn ℝ m f U)
    (hf : HelmholtzEquation k f U) (ht : 0 < t) :
    ∃ A : WavePacket n, CmError (closedBall 0 r) (⟨Runge.packet A k⟩ : JetField n m) ⟨f⟩ t := by
  let T : HelmholtzTarget n m k := {
    carrier := closedBall 0 r
    neighborhood := U
    field := f
    carrier_nonempty := ⟨0, mem_closedBall_self hr.le⟩
    carrier_compact := isCompact_closedBall _ r
    carrier_subset_neighborhood := hsub
    neighborhood_open := hU
    field_smooth := hf₂
    jet_smooth := hfm
    complement_connected := outside_connected hn hr
    helmholtz := hf }
  obtain ⟨A,hA⟩ := Runge.approximation hn hk (axis hn) T ht
  refine ⟨Runge.prependIncident A (axis hn), ht, ?_⟩
  intro a x hx
  have he := hA.2 a x hx
  unfold JetField.jet at he
  rw [Runge.output_eq] at he
  exact he

lemma control_region {K : Set (Point n)} (hK : IsCompact K) :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ closedBall (0:Point n) r ⊆ region n B ∧
      K ⊆ closedBall (0:Point n) r ∧ ∀ x ∈ K, ∀ y ∈ closedBall (0:Point n) P.R,
        x-y ∈ closedBall (0:Point n) r := by
  obtain ⟨R, hR, hbound⟩ := ebound hK
  have hr : 0 < R + P.R := add_pos hR P.pos
  obtain ⟨B, hB, hsub⟩ := ebound (isCompact_closedBall (0:Point n) (R+P.R))
  refine ⟨B, R+P.R, hB, hr, fun x hx => hsub x hx, ?_, ?_⟩
  · intro x hx
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_e x).trans ((hbound x hx).trans (le_add_of_nonneg_right P.pos.le))
  · intro x hx y hy
    rw [mem_closedBall, dist_zero_right] at hy ⊢
    exact (norm_sub_le _ _).trans
      (add_le_add ((norm_le_e x).trans (hbound x hx)) hy)

end Interior

/-- On a fixed compact set, small uniform error on a sufficiently large physical
ball controls all ordered directional derivatives through order m. The constants
are independent of the neighborhood and of the two Helmholtz solutions. -/
theorem interior {n : ℕ} {k : ℝ} {K : Set (Point n)} {ε : ℝ}
    (hn : 2 ≤ n) (hk : 0 < k) (m : ℕ) (hK : IsCompact K) (hε : 0 < ε) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ U : Set (Point n), IsOpen U → region n B ⊆ U →
    ∀ f g : Point n → ℂ, ContDiffOn ℝ 2 f U → ContDiffOn ℝ m f U →
      HelmholtzEquation k f U → ContDiffOn ℝ 2 g U → ContDiffOn ℝ m g U →
      HelmholtzEquation k g U → (∀ x ∈ region n B, ‖f x - g x‖ < δ) →
      CmError K (⟨f⟩ : JetField n m) ⟨g⟩ ε := by
  obtain ⟨P⟩ := Interior.exists_probe hn k
  obtain ⟨B,r,hB,hr,hs,hkK,hy⟩ := Interior.control_region P hK
  obtain ⟨η,hη,he⟩ := Interior.packet_estimate P m (half_pos hε)
  let δ := min (η/4) (ε/4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hη' : δ ≤ η/4 := min_le_left _ _
  have hε' : δ ≤ ε/4 := min_le_right _ _
  refine ⟨B,δ,hB,hδ,?_⟩
  intro U hU hsub f g hf₂ hfm hf hg₂ hgm hg hfg
  obtain ⟨A,hA⟩ := Interior.to_packet hn hk m hr hU (hs.trans hsub) f hf₂ hfm hf hδ
  obtain ⟨C,hC⟩ := Interior.to_packet hn hk m hr hU (hs.trans hsub) g hg₂ hgm hg hδ
  have hv (z : Point n) (hz : z ∈ closedBall (0:Point n) r) :
      ‖Runge.packet A k z - Runge.packet C k z‖ ≤ η := by
    have ha : ‖Runge.packet A k z - f z‖ < δ := cm_error_controls_values hA z hz
    have hc : ‖Runge.packet C k z - g z‖ < δ := cm_error_controls_values hC z hz
    rw [norm_sub_rev] at hc
    have ht := hfg z (hs hz)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f z) _).trans ?_
    linarith [norm_sub_le_norm_sub_add_norm_sub (f z) (g z) (Runge.packet C k z)]
  refine ⟨hε, ?_⟩
  intro a x hx
  have ha := hA.2 a x (hkK hx)
  have hc := hC.2 a x (hkK hx)
  have hmid := he A C x (fun y hy' => hv _ (hy x hx y hy')) a
  simp only [JetField.jet] at ha hc ⊢
  rw [norm_sub_rev] at ha
  refine (norm_sub_le_norm_sub_add_norm_sub _ (iteratedDirectionalDerivative a.val
    (Runge.packet A k) x) _).trans_lt ?_
  linarith [norm_sub_le_norm_sub_add_norm_sub
    (iteratedDirectionalDerivative a.val (Runge.packet A k) x)
    (iteratedDirectionalDerivative a.val (Runge.packet C k) x)
    (iteratedDirectionalDerivative a.val g x)]

end Layer
end Physical
end Passive
end
