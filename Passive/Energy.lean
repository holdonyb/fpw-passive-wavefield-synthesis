import Passive.Shield

/-! One-coordinate current inequality. A logarithmic cutoff removes the
need to assume normal derivatives or energy bounds at the obstacle. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n m : ℕ} {k : ℝ} {d : Point n} {K : Set (Point n)}

open Real (smoothTransition)
variable {t C : ℝ}

namespace Energy

lemma positive_square {s E Q J : ℝ} (hs : 0 ≤ s) (he : 0 ≤ E)
    (h : Q^2 + J^2 = s*E) (p d : ℝ) :
    0 ≤ p^2 * E + 4*p*d*Q + 4*d^2*s := by
  rcases eq_or_lt_of_le hs with hs|hs
  · subst s
    have hq : Q = 0 := by nlinarith [sq_nonneg J]
    simpa [hq] using mul_nonneg (sq_nonneg p) he
  apply nonneg_of_mul_nonneg_right _ hs
  have hh : s * (p^2 * E + 4*p*d*Q + 4*d^2*s) =
      (p*Q+2*d*s)^2 + (p*J)^2 := by
    linear_combination -p^2 * h
  rw [hh]
  positivity

lemma edge_square {s E Q J σ : ℝ} (h : Q^2 + J^2 = s*E)
    (hσ : σ = 1 ∨ σ = -1) : 0 ≤ s*E + 2*σ*Q*J := by
  rcases hσ with rfl|rfl
  · nlinarith [sq_nonneg (Q+J)]
  · nlinarith [sq_nonneg (Q-J)]

lemma component {s E Q J σ A g g' : ℝ} (hs : 0 ≤ s) (he : 0 ≤ E)
    (h : Q^2 + J^2 = s*E) (hσ : σ = 1 ∨ σ = -1) (ha : 0 ≤ A)
    (hg : 0 ≤ g) (hg' : 0 ≤ g') (hsmall : 4*s*g' ≤ A) (p d : ℝ) :
    -(2*A*g*d^2*s) + σ*g^2*(2*p*d*J) ≤
    2*p*d*g*(A*Q+σ*g*J) +
      p^2*(2*A*g'*Q^2 + 4*σ*g*g'*Q*J + A*g*E) := by
  have h1 := mul_nonneg (mul_nonneg ha hg) (positive_square hs he h p d)
  have h2 := mul_nonneg (mul_nonneg (sq_nonneg p) (mul_nonneg hg hg')) (edge_square h hσ)
  have h3 := mul_nonneg (mul_nonneg (sq_nonneg p) (mul_nonneg hg he))
    (sub_nonneg.mpr hsmall)
  have h4 := mul_nonneg (mul_nonneg (sq_nonneg p) (mul_nonneg ha hg')) (sq_nonneg Q)
  linear_combination h1/2 + 2*h2 + h3/2 + 2*h4

open scoped ComplexConjugate
open Complex (normSq)

def realPart (u v : ℂ) := (conj u * v).re
def flux (u v : ℂ) := (conj u * v).im

lemma square (u v : ℂ) : realPart u v ^ 2 + flux u v ^ 2 = normSq u * normSq v := by
  rw [← Complex.normSq_conj u,← Complex.normSq_mul,Complex.normSq_apply]
  simp only [realPart,flux,sq]

lemma along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point n → F} {x : Point n} (hf : DifferentiableAt ℝ f x) (v : Point n) :
    HasDerivAt (fun r : ℝ => f (x+r • v)) (fderiv ℝ f x v) 0 :=
  hf.hasFDerivAt.hasLineDerivAt v

variable {u v : ℝ → ℂ} {A σ p' : ℝ} {b z : ℂ}

lemma alongConj (h : HasDerivAt u b 0) :
    HasDerivAt (fun r => conj (u r)) (conj b) 0 :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

lemma alongNorm (h : HasDerivAt u b 0) :
    HasDerivAt (fun r => normSq (u r)) (2*realPart (u 0) b) 0 := by
  have e : (fun r => normSq (u r)) = fun r => (u r * conj (u r)).re := by
    simp [Complex.mul_conj]
  rw [e]
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (h.fun_mul (alongConj h))
  convert hh using 1 <;> try rfl
  simp [realPart,Complex.mul_re]
  ring

lemma alongReal (h : HasDerivAt u (v 0) 0) (hv : HasDerivAt v z 0) :
    HasDerivAt (fun r => realPart (u r) (v r)) (normSq (v 0)+realPart (u 0) z) 0 := by
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 ((alongConj h).fun_mul hv)
  convert hh using 1 <;> try rfl
  simp only [realPart,Complex.reCLM_apply,Complex.add_re]
  rw [mul_comm (conj (v 0)),Complex.mul_conj,Complex.ofReal_re]

lemma alongFlux (h : HasDerivAt u (v 0) 0) (hv : HasDerivAt v z 0) :
    HasDerivAt (fun r => flux (u r) (v r)) (flux (u 0) z) 0 := by
  have hh := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 ((alongConj h).fun_mul hv)
  convert hh using 1 <;> try rfl
  simp only [flux,Complex.imCLM_apply,Complex.add_im]
  rw [mul_comm (conj (v 0)),Complex.mul_conj,Complex.ofReal_im,zero_add]

def term (A σ t p : ℝ) (w z : ℂ) : ℝ :=
  p^2 * shield t (normSq w) * (A * realPart w z + σ*shield t (normSq w) * flux w z)

def rate (A σ t p d : ℝ) (u v z : ℂ) : ℝ :=
  let g := shield t (normSq u)
  let g' := deriv (shield t) (normSq u)
  let Q := realPart u v
  let J := flux u v
  2*p*d*g*(A*Q + σ*g*J) + p^2*(2*A*g'*Q^2 + 4*σ*g*g'*Q*J + A*g*normSq v) +
    p^2*g*(A*realPart u z + σ*g*flux u z)

lemma term_deriv {p : ℝ → ℝ} (h : HasDerivAt u (v 0) 0) (hv : HasDerivAt v z 0)
    (hp : HasDerivAt p p' 0) (ht : 0 < t) (A σ : ℝ) :
    HasDerivAt (fun r => term A σ t (p r) (u r) (v r))
      (rate A σ t (p 0) p' (u 0) (v 0) z) 0 := by
  have hg := ((shield_c1 ht).differentiable one_ne_zero (normSq (u 0))).hasDerivAt.comp 0
    (alongNorm h)
  have h1 := (hp.fun_pow 2).fun_mul hg
  have h2 := ((alongReal h hv).const_mul A).fun_add ((hg.const_mul σ).fun_mul (alongFlux h hv))
  convert h1.fun_mul h2 using 1 <;> try rfl
  simp only [rate,Function.comp_apply]
  ring

lemma term_lower (ht : 0 < t) (hc : 0 < C) (hC : ∀ y, deriv smoothTransition y ≤ C)
    (hσ : σ = 1 ∨ σ = -1) (p d : ℝ) (u v z : ℂ) :
    let g := shield t (normSq u)
    let a := 4*C*t
    (-(2*a*g*d^2*normSq u)) + σ*g^2*(2*p*d*flux u v) +
      p^2*g*(a*realPart u z + σ*g*flux u z) ≤ rate a σ t p d u v z := by
  have hg := shield_rate ht hc hC (normSq u)
  exact add_le_add_left (component (Complex.normSq_nonneg u) (Complex.normSq_nonneg v)
    (square u v) hσ (by positivity : 0 ≤ 4*C*t) (shield_range t _).1 hg.1
      (by linarith) p d) _

end Energy

end Conservation
end Passive
end
