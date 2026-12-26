import Passive.PinMass
import Passive.FarTests
import Passive.FarPair

/-! Testing against either radial wave extracts the same multiple of the value. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n m : ℕ} {k : ℝ} {d : Point n} {K : Set (Point n)}

open Energy Closure
variable {a b r : ℝ} {x y : Point n} {u v : Point n → ℂ} {c : Configuration n}
open scoped ComplexConjugate

lemma radial_small (R : Radial n k) (hn : 2 ≤ n) :
    Tendsto (fun s : ℝ => (s:ℂ)^(n-1) * R.f s) (𝓝[>] 0) (𝓝 0) := by
  rcases eq_or_lt_of_le hn with he|hh
  · have h := (R.nearTwo he.symm).mul (tendsto_log_mul_rpow_nhdsGT_zero one_pos).ofReal.neg
    simp only [Real.rpow_one,Complex.ofReal_zero,neg_zero,mul_zero,Complex.ofReal_mul] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with s hs hl
    have hd := Complex.ofReal_ne_zero.mpr (Real.log_neg (show 0 < s from hs) hl).ne
    rw [show n-1 = 1 by omega,pow_one]
    field_simp
  · have ht : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
        (Complex.continuous_ofReal.tendsto 0))
    have hc : (n:ℂ)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hh.ne')
    have h := (ht.mul (R.nearHigh hh)).div_const ((n:ℂ)-2)
    rw [zero_mul,zero_div] at h
    apply h.congr'
    filter_upwards with s
    rw [show n-1 = n-2+1 by omega,pow_succ]
    field_simp

lemma distance_punctured (y : Point n) :
    Tendsto (fun z => euclidean (z-y)) (𝓝[≠] y) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have ht : ContinuousAt (fun z => euclidean (z-y)) y :=
      econt.continuousAt.comp (continuousAt_id.sub continuousAt_const)
    simpa only [sub_self,ezero] using ht.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({y}ᶜ : Set (Point n))))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact epos (sub_ne_zero.mpr hz)

lemma pole_radial (R : Radial n k) (h : x ≠ y) :
    D (x-y) (pole R y) x = euclidean (x-y) * deriv R.f (euclidean (x-y)) := by
  have hx := epos (sub_ne_zero.mpr h)
  have hd : dot (ray (x-y)) (x-y) = euclidean (x-y) := by
    rw [rayEval,← euclidean_sq]
    field_simp
  rw [pole_d R hx,hd]

def screenLimits (y : Point n) (v : Point n → ℂ) : Prop :=
  Tendsto (fun z => (euclidean (z-y) : ℂ)^(n-1) * v z) (𝓝[≠] y) (𝓝 0) ∧
  Tendsto (fun z => (euclidean (z-y) : ℂ)^(n-2) * D (z-y) v z) (𝓝[≠] y) (𝓝 (-1))

lemma pole_limits (R : Radial n k) (hn : 2 ≤ n) (y : Point n) : screenLimits y (pole R y) := by
  refine ⟨(radial_small R hn).comp (distance_punctured y),?_⟩
  apply (R.nearD.comp (distance_punctured y)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have he : z ≠ y := hz
  simp only [Function.comp_apply,pole_radial R he,show n-1 = n-2+1 by omega,pow_succ,mul_assoc]

lemma screenLimits.conjugate (h : screenLimits y v) :
    screenLimits y (fun z => conj (v z)) := by
  have h1 : Tendsto (fun z => conj ((euclidean (z-y):ℂ)^(n-1) * v z)) (𝓝[≠] y)
      (𝓝 (conj 0)) := h.1.star
  have h2 : Tendsto (fun z => conj ((euclidean (z-y):ℂ)^(n-2) * D (z-y) v z)) (𝓝[≠] y)
      (𝓝 (conj (-1))) := h.2.star
  simpa only [screenLimits,conjugate_D,map_mul,map_pow,Complex.conj_ofReal,map_neg,map_one,
    map_zero] using And.intro h1 h2

lemma small_term (hn : 2 ≤ n) (hu : ContDiffAt ℝ 2 u y) (hv : screenLimits y v) :
    Tendsto (fun z => (euclidean (z-y) : ℂ)^(n-2) * v z * D (z-y) u z)
      (𝓝[≠] y) (𝓝 0) := by
  have hd := (hu.continuousAt_fderiv (by norm_num)).norm.tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({y}ᶜ : Set (Point n))))
  have ht := hv.1.norm.mul hd
  rw [norm_zero,zero_mul] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro z
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (enn _)]
  have he : ‖D (z-y) u z‖ ≤ ‖fderiv ℝ u z‖ * euclidean (z-y) :=
    ((fderiv ℝ u z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_le_e _) (norm_nonneg _))
  rw [show n-1 = n-2+1 by omega,pow_succ]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left he
      (mul_nonneg (pow_nonneg (enn _) _) (norm_nonneg _))
    _ = _ := by ring

lemma screenLimits.contact (hn : 2 ≤ n) (hu : ContDiffAt ℝ 2 u y) (hv : screenLimits y v) :
    Tendsto (germPair u v y) (𝓝[≠] y) (𝓝 (u y)) := by
  have hd := (small_term hn hu hv).sub (hu.continuousAt.continuousWithinAt.tendsto.mul hv.2)
  rw [mul_neg_one,zero_sub,neg_neg] at hd
  apply hd.congr'
  filter_upwards with z
  unfold germPair
  ring

theorem pair_representation (hn : 2 ≤ n) (hk : 0 < k)
    (ha : 0 < a) (hab : a < b) (hy : b < euclidean y)
    (hfar : ∀ x : Point n, a ≤ euclidean x → x ∈ exterior c)
    (hu : ContDiffOn ℝ 2 u (exterior c)) (he : HelmholtzEquation k u (exterior c))
    (hs : Sommerfeld n k u) (h : SoundSoft c u)
    (hv : WaveBound v) (hl : screenLimits y v) (hv' : ∀ x, x ≠ y → Regular k v x) :
    (∫ x, pairFlux a b u v x) = (mass n : ℂ) * u y := by
  have ku (x : Point n) (hx : a ≤ euclidean x) : GoodAt k u x :=
    ⟨hu.contDiffAt ((exterior_open c).mem_nhds (hfar x hx)),he x (hfar x hx)⟩
  have kv (x : Point n) (hx : x ≠ y) : GoodAt k v x :=
    ⟨(hv' x hx).smooth.of_le (by exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)), (hv' x hx).pde⟩
  apply contact hn (hl.contact hn (ku y (hab.trans hy).le).1)
  have hε : 0 < (euclidean y-b)/2 := by linarith
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hε)] with t ht hh
  change 0 < t at ht
  change t < (euclidean y-b)/2 at hh
  constructor
  · refine atFlux_integrable ht (by linarith) (fun z hz => (ku z ?_).1)
      (fun z hz => (kv z fun e => ?_).1)
    · linarith [hz.2,step_dist z y]
    · subst z
      have h0 := hz.1
      rw [sub_self,ezero] at h0
      linarith
  · symm
    apply tendsto_nhds_unique_of_eventuallyEq (far_pair hk hu he hs h hv) tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (euclidean y + 2*t)] with S hS
    exact flux_decompose ha hab ht (by linarith) hS ku kv

end Conservation
end Passive
end
