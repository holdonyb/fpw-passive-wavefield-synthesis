import Passive.Synthesis

/-! An exact strength ratio at arbitrary separation and a prescribed physical radius. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Equal
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open Physical.Beam Runge
variable {Q : Block n} {d : Point n} {M : ℕ} {W B ρ δ L : ℝ}

/-- Once the cap-to-strength ratio is prescribed, the radial scale is
determined by the sample count. We can make it at least the old scale. -/
lemma choose_scale (hn : 2 ≤ n) (hM : 0 < M) (hs : (M:ℝ)⁻¹ < ρ) :
    ∃ W : ℝ, radius M ≤ W ∧ W ^ spread n / (M:ℝ)^n = ρ := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hp := (inv_pos.mpr hm).trans hs
  have he := spread_pos hn
  let W := (ρ * (M:ℝ)^n) ^ (spread n)⁻¹
  have hw : 0 < W := Real.rpow_pos_of_pos (by positivity) _
  have hw' : W ^ spread n = ρ * (M:ℝ)^n :=
    Real.rpow_inv_rpow (by positivity) he.ne'
  refine ⟨W,?_,by rw [hw',mul_div_cancel_right₀ _ (by positivity)]⟩
  rw [← Real.rpow_le_rpow_iff (radius_pos hM).le hw.le he, hw']
  exact (div_le_iff₀ (pow_pos hm n)).mp ((radius_ratio n hM).le.trans hs.le)

/-- Pull back the perturbed centers by a similarity before applying the old
row estimate. Only the normalized distances enter the sum. -/
lemma stretch_pair (hM : 0 < M) (hB : 0 < B) (hW : radius M ≤ W)
    (hlarge : 4*L + 2*B < (M:ℝ)*Q.h)
    {c : Grid n M → Point n} (hc : ∀ i, euclidean (c i - W • Q.tag i) ≤ L)
    (i j : Grid n M) (hij : i ≠ j) :
    B < euclidean (c i - c j) ∧ ∀ l, W / euclidean (c i - c j) ≤
      major Q * M / ((gap (i l) (j l):ℝ)+1) := by
  have hr := radius_pos hM
  have hw := hr.trans_le hW
  let s := radius M / W
  have hs : 0 < s := div_pos hr hw
  have hs' : s ≤ 1 := (div_le_one hw).mpr hW
  have es (y : Point n) : euclidean (s • y) = s * euclidean y :=
    (Layer.escale s y).trans (by rw [abs_of_pos hs])
  have hsc : ∀ i, euclidean (s • c i - radius M • Q.tag i) ≤ L := by
    intro i
    have he : radius M • Q.tag i = s • W • Q.tag i := by
      rw [smul_smul,show s * W = radius M from div_mul_cancel₀ _ hw.ne']
    rw [he,← smul_sub,es]
    exact (mul_le_of_le_one_left (enonneg _) hs').trans (hc i)
  obtain ⟨h,h'⟩ := pair_estimate hM hB hlarge hsc i j hij
  rw [← smul_sub,es] at h
  refine ⟨h.trans_le (mul_le_of_le_one_left (enonneg _) hs'),fun l => ?_⟩
  specialize h' l
  rw [← smul_sub,es,div_mul_eq_div_div,
    show radius M / s = W from by unfold s; field_simp] at h'
  exact h'

def window (hM : 0 < M) (hW : 0 < W) (c : Grid n M → Point n) : Cloud n where
  N := M^n
  center := fun j => c (gridEquiv n M j)
  R := W
  N_pos := pow_pos hM _
  R_pos := hW

lemma window_mean (hM : 0 < M) (hW : 0 < W) (c : Grid n M → Point n)
    (k : ℝ) (d x : Point n) :
    (window hM hW c).mean k d x =
      (∑ j, focus k d W (c j) x) / (M:ℂ)^n := by
  rw [Cloud.mean]
  simp only [window,Nat.cast_pow]
  rw [← (gridEquiv n M).sum_comp]
  rfl

lemma window_sparse {c : Grid n M → Point n}
    (hn : 2 ≤ n) (hM : 0 < M) (hB : 0 < B) (hR : B < radius M) (hW : radius M ≤ W)
    (hw : W ^ spread n / (M:ℝ)^n = ρ) (hlarge : 4*L + 2*B < (M:ℝ)*Q.h)
    (hc : ∀ i, euclidean (c i - W • Q.tag i) ≤ L)
    (hb : ∀ i, W/2 ≤ euclidean (c i) ∧ euclidean (c i) ≤ 2*W) :
    (window hM ((radius_pos hM).trans_le hW) c).sparse (rowConstant Q) B (ρ+1) := by
  have hpair := stretch_pair hM hB hW hlarge hc
  rw [Cloud.sparse]
  simp only [window,Nat.cast_pow,hw]
  refine ⟨hR.trans_le hW,lt_add_one ρ,fun i => hb _,fun i j he => (hpair _ _
    ((gridEquiv n M).injective.ne he)).1,fun i => ?_⟩
  have h := row_sum hn (major_ge Q) ((radius_pos hM).le.trans hW)
    (c:=c) (fun a b hab => (hpair a b hab).2) (gridEquiv n M i)
  rw [← (gridEquiv n M).sum_comp] at h
  simpa only [Equiv.apply_eq_iff_eq,rowConstant] using! h

/-- Exact mass for a prescribed positive cap, even at arbitrary separation. -/
theorem prescribed_sample (hn : 2 ≤ n) (hk : 0 < k) (hQ : Q.Safe d)
    (hscale : 0 < ρ) (z : ℂ) (hz : ‖z‖ = 1) (B δ : ℝ) (hB : 0 < B) (hδ : 0 < δ) :
    ∃ P : Cloud n, P.sparse (rowConstant Q) B (ρ+1) ∧ P.R ^ spread n / P.N = ρ ∧
      ∀ x, euclidean x ≤ B → ‖P.mean k d x - z * Q.H k x‖ < δ := by
  obtain ⟨hband,c,hc,hphase⟩ := hQ
  have hsmall := half_pos (half_pos hδ)
  obtain ⟨s,hs,htol⟩ := point_tolerance n hsmall
  obtain ⟨τ,hτ,huni⟩ :=
    uniform_wave k (isCompact_closedBall (0 : Point n) B) hsmall
  obtain ⟨M,hM,hR,hinv,hlarge,hex,hr,hmesh⟩ :=
    mesh Q B (extra k c) hscale hs hτ
  obtain ⟨W,hW,hw⟩ := choose_scale hn hM hinv
  have hw' := (radius_pos hM).trans_le hW
  choose Y hy1 hy2 hy3 using fun i : Grid n M =>
    point_sample hk hc hz (hex.trans_le hW) (hr.trans_le (mul_le_mul_of_nonneg_left hW hs.le))
      (hband (tag_mem Q hM i))
      (hphase _ (tag_mem Q hM i)) htol
  refine ⟨window hM hw' Y, window_sparse hn hM hB hR hW hw hlarge hy1 hy2,
    by simpa only [window,Nat.cast_pow] using hw, ?_⟩
  intro x hx
  have hx' : x ∈ closedBall (0:Point n) B := by
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le _).trans hx
  have hf : ContinuousOn (fun y => z * wave k y x) Q.full :=
    continuousOn_const.mul (Block.wave_contOn hband k x)
  have hEq : Q.avg (fun y => z * wave k y x) = z * Q.H k x := by
    rw [Block.H, Block.avg, Block.avg, integral_const_mul, mul_div_assoc]
  rw [window_mean, ← hEq]
  refine lt_of_le_of_lt (grid_compare hM hf ?_) (half_lt_self hδ)
  intro i y hy
  have hd : dist y (Q.tag i) < τ :=
    ((subblock Q hM i).dist hy).trans_lt hmesh
  have hu := huni y (hband (subblock_sub Q hM i hy))
    (Q.tag i) (hband (tag_mem Q hM i)) hd x hx'
  apply (norm_sub_le_norm_sub_add_norm_sub _ (z * wave k (Q.tag i) x) _).trans
  rw [← mul_sub, norm_mul, hz, one_mul, norm_sub_rev (z * wave k (Q.tag i) x)]
  exact ((add_lt_add hu (hy3 i x)).trans_eq (add_halves (δ/2))).le
end Equal
end Passive
end
