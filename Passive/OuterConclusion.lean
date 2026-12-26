import Passive.OuterLimits

/-! Two phases of the source radius separate a wave from its conjugate.
The resulting annihilation on all plane waves extends to all outside poles. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open Closure
open scoped ComplexConjugate
variable {a b ε δ : ℝ} {x d : Point n} {u v w : Point n → ℂ}

namespace Outer

/-- Every unit phase occurs at arbitrarily large positive radii. -/
lemma phase_frequent (hk : 0 < k) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ᶠ r : ℝ in atTop, cis k r = z := by
  apply frequently_atTop.mpr
  intro t
  obtain ⟨s,hs,_,he⟩ := Beam.reach hk zero_lt_one (le_refl 1) hz t
  rw [mul_one] at he
  exact ⟨t+s, le_add_of_nonneg_right hs, he⟩

lemma phase_conjugate (k r : ℝ) : cis (-k) r = conj (cis k r) := by
  rw [cis, cis, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.ofReal_neg]
  congr 1
  ring

abbrev EqualTests (R : Radial n k) (a b : ℝ) (u : Point n → ℂ) : Prop :=
  ∀ y : Point n, b < euclidean y →
    L a b u (pole R y) = L a b u (fun x => conj (pole R y x))

lemma phase_relation (R : Radial n k) (ha : 0 < a) (hab : a < b)
    (he : EqualTests R a b u) (hd : dot d d = 1) {r : ℝ} (hr : b < r) :
    cis k r * L a b u (scaledPole R d r) =
      conj (cis k r) * L a b u (fun x => conj (scaledPole R d r x)) := by
  have hy : b < euclidean (r • d) := by rwa [source_length hd (ha.trans (hab.trans hr))]
  have hs (x : Point n) (hx : x ∈ shell n a b) : Regular k (pole R (r • d)) x :=
    pole_regular_on R (hx.2.trans_lt hy)
  have hp : ShellSmooth a b (pole R (r • d)) := fun x hx => twice (hs x hx)
  have hq : ShellSmooth a b (fun x => conj (pole R (r • d) x)) :=
    fun x hx => twice (conjugate_regular (hs x hx))
  unfold scaledPole
  simp only [map_mul]
  rw [L_scale ha hab u hp, L_scale ha hab u hq, he _ hy]
  simp only [outgoingScale, phase_conjugate, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

/-- At phases 1 and i the limits must be equal and opposite, respectively. -/
lemma scaled_plane_zero (R : Radial n k) (hn : 2 ≤ n) (hk : 0 < k)
    (ha : 0 < a) (hab : a < b) (hu : ShellSmooth a b u) (he : EqualTests R a b u)
    (hd : dot d d = 1) : L a b u (scaledPlane R d) = 0 := by
  obtain ⟨hf,hg⟩ := L_limits R hn hk ha hab hu hd
  have hphase (z : ℂ) (hz : ‖z‖ = 1) :
      z * L a b u (scaledPlane R d) = conj z * L a b u (fun x => conj (scaledPlane R d x)) := by
    apply tendsto_nhds_unique_of_frequently_eq (hf.const_mul z) (hg.const_mul (conj z))
    refine ((phase_frequent hk hz).and_eventually (eventually_gt_atTop b)).mono ?_
    rintro r ⟨rfl,hr⟩
    exact phase_relation R ha hab he hd hr
  have h1 := hphase 1 norm_one
  have hi := hphase I Complex.norm_I
  rw [map_one, one_mul, one_mul] at h1
  rw [Complex.conj_I, ← h1, neg_mul, ← mul_neg] at hi
  have h := mul_left_cancel₀ Complex.I_ne_zero hi
  linear_combination h / 2

lemma plane_zero (R : Radial n k) (hn : 2 ≤ n) (hk : 0 < k)
    (ha : 0 < a) (hab : a < b) (hu : ShellSmooth a b u) (he : EqualTests R a b u)
    (d : Point n) (hd : dot d d = 1) : L a b u (planeWave k d) = 0 := by
  have h := scaled_plane_zero R hn hk ha hab hu he (negative_unit hd)
  have hv : ShellSmooth a b (planeWave k d) := fun _ _ => (planeWave_contDiff k d).contDiffAt
  unfold scaledPlane at h
  rw [neg_neg, L_scale ha hab u hv] at h
  exact (mul_eq_zero.mp h).resolve_left R.c_ne

end Outer

/-- A shell functional agreeing on each exterior pole and its conjugate
vanishes on every exterior pole. Only the fixed shell requires regularity of u. -/
theorem shell_pole_zero (R : Radial n k) (hn : 2 ≤ n) (hk : 0 < k)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {u : Point n → ℂ}
    (hu : ∀ x ∈ Closure.shell n a b, ContDiffAt ℝ 2 u x)
    (he : ∀ y : Point n, b < euclidean y →
      (∫ x, pairFlux a b u (pole R y) x) = ∫ x, pairFlux a b u (fun z => conj (pole R y z)) x) :
    ∀ y : Point n, b < euclidean y → (∫ x, pairFlux a b u (pole R y) x) = 0 :=
  fun _ hy => Outer.plane_to_pole R hn hk ha hab hu
    (Outer.plane_zero R hn hk ha hab hu he) hy

end Conservation
end Passive
end
