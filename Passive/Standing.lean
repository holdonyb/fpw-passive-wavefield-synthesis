import Passive.TurningPoint

/-! Small-frequency radial profiles positive in value and radial derivative outside a fixed ball. -/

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

open scoped ComplexConjugate

variable (R : Radial n k)

/-- The radial Dirichlet combination, normalized by its slope at the rim. -/
def combo (a : ℝ) : ℂ →L[ℝ] ℂ :=
  (Closure.twist (deriv R.f a) (R.f a))⁻¹ •
    (conj (R.f a) • ContinuousLinearMap.id ℝ ℂ - R.f a • Complex.conjCLE.toContinuousLinearMap)

lemma combo_eval (a : ℝ) (z : ℂ) : combo R a z =
    (Closure.twist (deriv R.f a) (R.f a))⁻¹ * Closure.twist z (R.f a) := by
  change (Closure.twist _ _)⁻¹ * (conj (R.f a) * z - R.f a * conj z) = _
  unfold Closure.twist
  ring

lemma combo_zero (a : ℝ) : combo R a (R.f a) = 0 := by
  rw [combo_eval]
  simp [Closure.twist]

lemma combo_slope (hn : 2 ≤ n) (hk : 0 < k) (ha : 0 < a) :
    combo R a (deriv R.f a) = 1 := by
  rw [combo_eval,inv_mul_cancel₀ (outgoing_twist R hn hk ha)]

lemma combo_regular (hx : 0 < euclidean (x-y)) :
    Regular k (fun z => combo R a (R.f (euclidean (z-y)))) x := by
  let c := (Closure.twist (deriv R.f a) (R.f a))⁻¹
  have h := pole_regular R hx
  apply ((h.mul (c * conj (R.f a))).add ((conjugate_regular h).mul (-c * R.f a))).congr
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [combo_eval]
    unfold c Closure.twist pole
    ring

lemma derivative_weighted (hn : 2 ≤ n) (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => x^(n-1) • deriv R.f x)
      (-((k^2*r^(n-1)) • R.f r)) r := by
  have hp := (hasDerivAt_id' r).fun_pow (n-1)
  have hd := ((dfsmooth R hr).differentiableAt (by simp)).hasDerivAt
  convert hp.smul hd using 1 <;> try rfl
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_natCast,
    Complex.ofReal_one,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  have h0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have heq : (r:ℂ)^(n-1) = (r:ℂ)^(n-1-1) * r := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n-1)]
  have hadd : deriv (deriv R.f) r =
      -(((n:ℂ)-1)/r) * deriv R.f r - (k:ℂ)^2 * R.f r := by
    linear_combination R.ode _ hr
  rw [hadd,heq]
  field_simp
  ring

lemma combo_pos (hn : 2 ≤ n) (hk : 0 < k) (ha : 0 < a)
    (hm : k^2 * b^(n-1) * b * b < a^(n-1)) (hr : r ∈ Ioc a b) :
    0 < (combo R a (R.f r)).re ∧ 0 < (combo R a (deriv R.f r)).re := by
  let L := Complex.reCLM.comp (combo R a)
  have hz : L (R.f a) = 0 := by simp [L,combo_zero]
  have h1 : L (deriv R.f a) = 1 := by simp [L,combo_slope R hn hk ha]
  refine positive_slope (g := fun x => L (R.f x)) (h := fun x => L (deriv R.f x))
    ha hz h1 ?_ ?_ ?_ hm _ hr
  · intro x hx
    exact L.hasFDerivAt.comp_hasDerivAt x
      ((fsmooth R hx).differentiableAt (by simp)).hasDerivAt
  · intro x hx
    have hw := L.hasFDerivAt.comp_hasDerivAt x (derivative_weighted R hn hx)
    simpa only [Function.comp_def,map_neg,map_smul,smul_eq_mul] using hw
  · intro x hx
    exact L.continuous.continuousAt.comp (dfsmooth R hx).continuousAt

def standing (p : Ball n) (z : Point n) : ℂ :=
  combo R p.radius (R.f (euclidean (z-p.center)))

variable {p : Ball n}

lemma standing_regular (h : x ∈ (singleBall p).zone) : Regular k (standing R p) x :=
  combo_regular R (p.radius_pos.trans (h ()))

def standing_local (K : Set (Point n)) (p : Ball n) :
    Local k K (singleBall p) (standing R p) where
  U := univ
  opened := isOpen_univ
  surrounding := subset_univ _
  two := fun _ hx => (twice (standing_regular R hx.2)).contDiffWithinAt
  pde := fun _ hx => (standing_regular R hx.2).pde
  trace := by
    intro i u
    have h : 0 < euclidean (rim p u.val - p.center) := by
      rw [onrim]
      exact p.radius_pos
    have hc : ContinuousAt (standing R p) (rim p u.val) :=
      (combo_regular R (a := p.radius) h).smooth.continuousAt
    have he : standing R p (rim p u.val) = 0 := by rw [standing,onrim,combo_zero]
    exact he ▸ hc.continuousWithinAt.tendsto

lemma standing_positive (hn : 2 ≤ n) (hk : 0 < k)
    (hm : k^2 * b^(n-1) * b * b < p.radius^(n-1))
    (hx : euclidean (x-p.center) ∈ Ioc p.radius b) :
    0 < (standing R p x).re ∧ 0 < (D (x-p.center) (standing R p) x).re := by
  obtain ⟨hp,hd⟩ := combo_pos R hn hk p.radius_pos hm hx
  refine ⟨hp,?_⟩
  have ht := p.radius_pos.trans hx.1
  have ha := (combo R p.radius).hasFDerivAt.comp_hasDerivAt _
     ((fsmooth R ht).differentiableAt (by simp)).hasDerivAt
  have hh : dot (ray (x-p.center)) (x-p.center) = euclidean (x-p.center) := by
    rw [← rayself ht]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  change 0 < (D _ (fun y => (combo R p.radius ∘ R.f) (euclidean (y-p.center))) x).re
  rw [Drad ht ha.differentiableAt _,ha.deriv,hh,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_pos ht hd
end Sharp
end Passive
end
