import Passive.KernelRange
import Passive.Shell

/-! Paired approximation of the weakly singular single-sphere remainder. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open Physical.Spherical

/-- Uniform probability measure, with its verified trace formula. -/
def data (hn : 2 ≤ n) : SphereData n where
  μ := uniform n
  prob := uniform_prob hn
  trace := fun _ _ _ hA hB h0 hf v => trace_lim hn hA hB h0 hf v
  error_cont := fun _ _ hB h0 hf => error_continuous hn hB h0 hf
  error_bound := fun _ _ _ _ _ C M hC hM hB hf v => error_le hn C M hC hM hB hf v

lemma never_zero (R : Radial n k) (hn : 2 ≤ n) (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    R.f r ≠ 0 := by
  intro h
  apply Closure.outgoing_twist R hn hk hr
  simp [Closure.twist,h]

def capKernel (B : ℝ → ℂ) (hb : ContinuousOn B (Ici 0))
    {δ : ℝ} (hd : 0 < δ) : Kernel n :=
  let r := fun p : Sph n × Sph n => euclidean (p.1.val - p.2.val)
  have hr : Continuous r := Spherical.econt.comp (by fun_prop)
  ⟨fun p => B (r p) / ((max δ (r p):ℝ):ℂ)^(n-2),
   (hb.comp_continuous hr (fun _ => nonneg _)).div (by fun_prop)
      fun p => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ((hd.trans_le (le_max_left _ _)).ne'))⟩

def tail (n : ℕ) (B : ℝ → ℂ) (δ r : ℝ) : ℂ :=
  B r * ((1 - (r / max δ r)^(n-2) : ℝ) : ℂ)

lemma tail_small {B : ℝ → ℂ} (hb : ContinuousOn B (Ici 0)) (h0 : B 0 = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Icc (0:ℝ) 2, ‖tail n B δ r‖ ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousWithinAt_iff.mp (hb 0 self_mem_Ici) ε he
  refine ⟨δ,hδ,fun r hr => ?_⟩
  rcases lt_or_ge r δ with ht|ht
  · have hp := hr.1
    have hw := h hp (by rwa [Real.dist_eq,sub_zero,abs_of_nonneg hp])
    rw [h0,dist_zero_right] at hw
    have hu : (r/δ)^(n-2) ≤ 1 := pow_le_one₀ (div_nonneg hp hδ.le) ((div_le_one hδ).mpr ht.le)
    rw [tail,max_eq_left ht.le,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hu)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ (by positivity))).trans hw.le
  · simp [tail,max_eq_right ht,div_self (hδ.trans_le ht).ne',he.le]

lemma tail_split (B : ℝ → ℂ) (hz : B 0 = 0) {r δ : ℝ} (hd : 0 < δ) :
    B r / (r:ℂ)^(n-2) - B r / ((max δ r:ℝ):ℂ)^(n-2) =
      tail n B δ r / (r:ℂ)^(n-2) := by
  by_cases hr : r = 0
  · simp [hr,hz,tail]
  have h1 := Complex.ofReal_ne_zero.mpr hr
  have h2 := Complex.ofReal_ne_zero.mpr ((hd.trans_le (le_max_left δ r)).ne')
  rw [tail,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_div,div_pow]
  field_simp

lemma cap_diff (hn : 2 ≤ n) (B : ℝ → ℂ) (hb : ContinuousOn B (Ici 0)) (hz : B 0 = 0)
    {δ : ℝ} (hd : 0 < δ) (f : Density n) (v : Sph n) :
    traceError (uniform n) B f v - applyK (data hn) (capKernel B hb hd) f v =
      traceError (uniform n) (tail n B δ) f v := by
  let K : Kernel n := capKernel B hb hd
  have hi := layer_integrable (amp_cont hb f.continuous) (weak_bound hn (sph_unit v).ge)
  have hj : Integrable (fun u => f u * K (v,u)) (uniform n) :=
    cInt (data hn) (by fun_prop)
  rw [applyK_eval,error_eq,error_eq]
  change _ - (∫ u, f u * K (v,u) ∂uniform n) = _
  rw [← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards with u
  have he := congrArg (fun c : ℂ => c * f u)
    (tail_split (n := n) B hz (r := euclidean (v.val - u.val)) hd)
  simp only [layer,weak,amp,sep,Complex.ofReal_inv,Complex.ofReal_pow]
  change _ - f u * (B (euclidean (v.val - u.val)) /
    ((max δ (euclidean (v.val - u.val)):ℝ):ℂ)^(n-2)) = _
  simp only [div_eq_mul_inv] at he ⊢
  linear_combination he

def selfPart (hn : 2 ≤ n) (R : Radial n k) (b : Ball n) (f : Density n) :=
  imprint R (data hn) b f - f

theorem self_paired (hn : 2 ≤ n) (hk : 0 < k) (R : Radial n k) (b : Ball n) :
    Paired (dual (data hn)) (selfPart hn R b) := by
  apply symmetric_paired _ _ (by simp [selfPart,imprint_zero])
  intro ε he
  obtain ⟨δ,hd,hd'⟩ := tail_small (n := n) (TraceAux.B_cont R b) (TraceAux.B_zero R b) he
  let K : Kernel n := capKernel (TraceAux.B R b) (TraceAux.B_cont R b) hd
  refine ⟨K, fun x y => ?_, fun f g => ?_⟩
  · simp only [K,capKernel,ContinuousMap.coe_mk,ecomm x.val y.val]
  · have heq : selfPart hn R b f - selfPart hn R b g = selfPart hn R b (f-g) := by
      unfold selfPart
      rw [sub_sub_sub_comm,imprint_sub hn R _ b (fun _ => never_zero R hn hk b.radius_pos)]
    rw [sub_sub_sub_comm,heq,applyK_sub]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro v
    simp only [selfPart,imprint,ContinuousMap.coe_mk,ContinuousMap.sub_apply,add_sub_cancel_left]
    rw [show (data hn).μ = uniform n from rfl,cap_diff hn _ _ (TraceAux.B_zero R b)]
    exact error_le hn _ _ he.le (norm_nonneg _) hd' (fun u => (f-g).norm_coe_le_norm u) v
end Boundary
end Passive
end
