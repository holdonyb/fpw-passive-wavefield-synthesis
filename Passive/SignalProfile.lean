import Passive.BallSignal
import Passive.MovingBalls

/-! Decay and approximation of plane waves by transformed cloud profiles. -/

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
variable {a b B ε : ℝ} {x d : Point n} {Q : Block n}

def view (b : ℝ) {H : Point n → ℂ} (hc : Continuous H) (x : Point n) : Window n b :=
  ⟨fun z => H (x - z.val), hc.comp (continuous_const.sub continuous_subtype_val)⟩

lemma cloud_continuous (U : Cloud n) (k : ℝ) (d : Point n) : Continuous (U.mean k d) := by
  unfold Cloud.mean
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  apply continuous_const.mul
  exact (planeWave_contDiff k _).continuous

lemma profile_continuous (hn : 2 ≤ n) (hk : 0 < k) (hs : Q.Safe d) :
    Continuous (Q.H k) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let B := euclidean x+1
  have hb : 0 < B := by unfold B; linarith [enn x]
  obtain ⟨P,_,_,hp⟩ := prescribed_sample hn hk hs (one_pos : (0:ℝ)<1) 1 norm_one
    B (ε/3) hb (by positivity)
  have hx : euclidean x < B := lt_add_one _
  filter_upwards [Layer.econt.continuousAt.eventually (gt_mem_nhds hx),
    (cloud_continuous P k d).continuousAt.eventually
      (Metric.ball_mem_nhds (P.mean k d x) (show 0 < ε/3 by positivity))] with y hy hm
  have hy' := hp y hy.le
  have hx' := hp x hx.le
  rw [one_mul] at hy' hx'
  apply lt_of_le_of_lt (dist_triangle4 _ (P.mean k d y) (P.mean k d x) _)
  rw [dist_comm _ (P.mean k d y),dist_eq_norm,dist_eq_norm (P.mean k d x)]
  exact (add_lt_add (add_lt_add hy' (show dist (P.mean k d y) (P.mean k d x) < ε/3 from hm))
    hx').trans_le (by linarith)

lemma eval_delta (F : StrongDual ℂ (Window n b)) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v w : Window n b,
      (∀ z, ‖v z - w z‖ ≤ δ) → ‖F v - F w‖ < ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (F.continuous.continuousAt (x := 0)) ε hε
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro v w h
  rw [← map_sub]
  have hl : dist (v-w) 0 < δ := by
    rw [dist_zero_right]
    exact ((ContinuousMap.norm_le _ (half_pos hδ).le).mpr h).trans_lt (half_lt_self hδ)
  simpa only [map_zero,dist_zero_right] using hd hl

variable {H J : Point n → ℂ}

lemma view_eval (b : ℝ) (hc : Continuous H) (x : Point n) (z : region n (b+1)) :
    view b hc x z = H (x-z.val) := rfl

lemma view_wave (k : ℝ) (v : Point n) (F : StrongDual ℂ (Window n b)) (x : Point n) :
    F (view b (planeWave_contDiff k v).continuous x) =
      F (plane k b (-v)) * planeWave k v x := by
  have he : view b (planeWave_contDiff k v).continuous x =
      planeWave k v x • plane k b (-v) := by
    ext z
    rw [view_eval]
    change planeWave k v (x-z.val) =
      planeWave k v x * NormedSpace.exp (phaseMap k b (-v)) z
    rw [phase_law,sub_eq_add_neg,Move.wave_sum]
    congr 1
    simp only [planeWave,dot,Pi.neg_apply,mul_neg,neg_mul]
  rw [he,map_smul,smul_eq_mul,mul_comm]

lemma view_decay (F : StrongDual ℂ (Window n b)) (hc : Continuous H)
    (hd : Tendsto H (infinityE n) (𝓝 0)) :
    Tendsto (fun x => F (view b hc x)) (infinityE n) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := eval_delta F hε
  obtain ⟨C,hC⟩ := farCriterion.mp (Metric.tendsto_nhds.mp hd _ hδ)
  refine farCriterion.mpr ⟨C+(b+1),?_⟩
  intro x hx
  rw [dist_zero_right,← sub_zero (F _),← map_zero F]
  apply he
  intro z
  have h : euclidean z.val ≤ b+1 := z.property
  have hh := hC (x-z.val) (by linarith [Layer.elower x z.val])
  simpa [view_eval] using hh.le

lemma near_wave (hn : 2 ≤ n) (F : StrongDual ℂ (Window n b))
    (hf : ∃ z, dot z z = 1 ∧ F (plane k b z) ≠ 0) {v : Point n}
    (hv : dot v v = 1) (B : ℝ) (hε : 0 < ε) :
    ∃ w, dot w w = 1 ∧ F (plane k b (-w)) ≠ 0 ∧
      ∀ x, euclidean x ≤ B → ‖planeWave k w x - planeWave k v x‖ < ε := by
  refine near_nonzero hn F hf hv ?_
  have ht := (plane_analytic k B v).continuousAt
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ hε)] with w hw x hx
  let y : region n (B+1) := ⟨x,hx.trans (lt_add_one _).le⟩
  have h : dist (plane k B w y) (plane k B v y) < ε :=
    (ContinuousMap.dist_apply_le_dist y).trans_lt hw
  simpa only [plane,phase_law,dist_eq_norm,y] using h

def screenedProfile (F : StrongDual ℂ (Window n b)) (hn : 2 ≤ n) (hk : 0 < k)
    (hs : Q.Safe d) (x : Point n) := F (view b (profile_continuous hn hk hs) x)

lemma screened_decay (F : StrongDual ℂ (Window n b)) (hn : 2 ≤ n) (hk : 0 < k)
    (hs : Q.Safe d) : Tendsto (screenedProfile F hn hk hs) (infinityE n) (𝓝 0) := by
  apply view_decay
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨C,hC⟩ := decay hn hk hs.1 e he
  exact farCriterion.mpr ⟨C,fun x hx => by simpa using hC x hx⟩

lemma subtract_bound (x y : Point n) : euclidean (x-y) ≤ euclidean x + euclidean y := by
  have h := Layer.etris x 0 y
  rwa [ecomm 0 y,sub_zero,sub_zero] at h

lemma screen_target (F : StrongDual ℂ (Window n b))
    (hf : ∃ z, dot z z = 1 ∧ F (plane k b z) ≠ 0)
    (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    {v : Point n} (hv : dot v v = 1)
    {K : Set (Point n)} (hK : IsCompact K) {β : ℂ} (hβ : β ≠ 0) (hε : 0 < ε) :
    ∃ (Q : Block n) (hs : Q.Safe d) (γ : ℂ), γ ≠ 0 ∧
      ∀ x ∈ K, ‖γ * screenedProfile F hn hk hs x - β * planeWave k v x‖ ≤ ε := by
  obtain ⟨C,_,hC⟩ := ebound hK
  have hβ' := norm_pos_iff.mpr hβ
  obtain ⟨w,hw,hw',hclose⟩ := near_wave hn F hf hv C (div_pos (half_pos hε) hβ')
  let γ := β / F (plane k b (-w))
  have hγ : γ ≠ 0 := div_ne_zero hβ hw'
  have hγ' := norm_pos_iff.mpr hγ
  obtain ⟨δ,hδ,he⟩ := eval_delta F (div_pos (half_pos hε) hγ')
  obtain ⟨Q,hs,hq⟩ := exists_safe hn hd hw (regcompact n (C+(b+1))) hδ k
  refine ⟨Q,hs,γ,hγ,?_⟩
  intro x hx
  have h1 := (lt_div_iff₀' hβ').mp (hclose x (hC x hx))
  have h2 : ‖screenedProfile F hn hk hs x - F (view b (planeWave_contDiff k w).continuous x)‖ <
      ε/2 / ‖γ‖ := by
    apply he
    intro z
    rw [view_eval,view_eval]
    exact Q.avg_close (Block.wave_contOn hs.1 k _) fun y hy =>
      (hq _ hy _ ((subtract_bound x z.val).trans (add_le_add (hC x hx) z.property))).le
  refine (norm_sub_le_norm_sub_add_norm_sub _ (β * planeWave k w x) _).trans ?_
  have hm : γ * F (view b (planeWave_contDiff k w).continuous x) = β * planeWave k w x := by
    rw [view_wave,← mul_assoc,show γ * F (plane k b (-w)) = β from div_mul_cancel₀ _ hw']
  rw [← mul_sub β,← hm,← mul_sub,norm_mul,norm_mul]
  exact (add_lt_add ((lt_div_iff₀' hγ').mp h2) h1).le.trans_eq (add_halves _)
end Size
end Passive
end
