import Passive.ExactShell

/-! A quantitative interval of strict increase for a radial Dirichlet profile. -/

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

variable {g h : ℝ → ℝ} {j : ℕ}

lemma mvt {z : ℝ} (haz : a < z) {g h : ℝ → ℝ}
    (d : ∀ x ∈ Icc a z, HasDerivAt g (h x) x) :
    ∃ c ∈ Ioo a z, g z - g a = h c * (z - a) := by
  obtain ⟨c,hc,h'⟩ := exists_hasDerivAt_eq_slope g h haz
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => d x (Ioo_subset_Icc_self hx))
  exact ⟨c,hc,((eq_div_iff (sub_pos.mpr haz).ne').mp h').symm⟩

lemma increase {z : ℝ} (haz : a < z) (ga : g a = 0)
    (d : ∀ x ∈ Icc a z, HasDerivAt g (h x) x) (hp : ∀ x ∈ Ioo a z, 0 < h x) : 0 < g z := by
  obtain ⟨c,hc,h'⟩ := mvt haz d
  rw [ga,sub_zero] at h'
  rw [h']
  exact mul_pos (hp c hc) (sub_pos.mpr haz)

lemma before_zero {z : ℝ} (ha : 0 < a) (ga : g a = 0) (ha' : h a = 1)
    (d : ∀ x ∈ Icc a z, HasDerivAt g (h x) x)
    (e : ∀ x ∈ Icc a z, HasDerivAt (fun y => y^j * h y) (-(k^2 * x^j * g x)) x)
    (hp : ∀ x ∈ Ioo a z, 0 < h x) :
    ∀ c ∈ Ioo a z, g c ≤ z := by
  intro c hc
  obtain ⟨s,hs,hs'⟩ := mvt hc.1 (fun x hx => d x (Icc_subset_Icc_right hc.2.le hx))
  obtain ⟨t,ht,ht'⟩ := mvt hs.1 (fun x hx => e x (Icc_subset_Icc_right (hs.2.trans hc.2).le hx))
  have hg : 0 < g t := by
    have htz := ht.2.trans (hs.2.trans hc.2)
    exact increase ht.1 ga (fun x hx => d x (Icc_subset_Icc_right htz.le hx))
      (fun x hx => hp x ⟨hx.1,hx.2.trans htz⟩)
  have ht0 := ha.trans ht.1
  have hsu : s^j * h s ≤ a^j := by
    rw [ha',mul_one] at ht'
    apply sub_nonpos.mp
    rw [ht']
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr hs.1.le)
  have hs0 := ha.trans hs.1
  have hs1 : h s ≤ 1 := by
    apply le_of_mul_le_mul_left _ (pow_pos hs0 j)
    rw [mul_one]
    exact hsu.trans (pow_le_pow_left₀ ha.le hs.1.le _)
  rw [ga, sub_zero] at hs'
  rw [hs']
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hc.1.le) hs1).trans (by linarith [hc.2])

/-- A comparison argument up to a first turning point. -/
theorem positive_slope (ha : 0 < a) (ga : g a = 0) (ha' : h a = 1)
    (d : ∀ x, 0 < x → HasDerivAt g (h x) x)
    (e : ∀ x, 0 < x → HasDerivAt (fun y => y^j * h y) (-(k^2 * x^j * g x)) x)
    (hh : ∀ x, 0 < x → ContinuousAt h x) (hm : k^2 * b^j * b * b < a^j) :
    ∀ r ∈ Ioc a b, 0 < g r ∧ 0 < h r := by
  let S := {x | x ∈ Icc a b ∧ h x ≤ 0}
  have hc : IsClosed S := isClosed_Icc.isClosed_le
    (fun x hx => (hh x (ha.trans_le hx.1)).continuousWithinAt) continuousOn_const
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset hc (fun _ hx => hx.1)
  have hp (x : ℝ) (hx : x ∈ Icc a b) : 0 < h x := by
    by_contra! hn
    obtain ⟨z,hz,hz'⟩ := hS.exists_isMinOn ⟨x,hx,hn⟩ continuousOn_id
    have haz : a < z := hz.1.1.lt_of_ne fun had => by
      have : h a ≤ 0 := had.symm ▸ hz.2
      exact not_le_of_gt (ha'.symm ▸ one_pos) this
    have hzb : z ≤ b := hz.1.2
    have hp' (t : ℝ) (ht : t ∈ Ioo a z) : 0 < h t := by
      by_contra! hn'
      exact ht.2.not_ge (hz'.le ⟨⟨ht.1.le,ht.2.le.trans hzb⟩,hn'⟩)
    have de := fun t (ht : t ∈ Icc a z) => d t (ha.trans_le ht.1)
    have ee := fun t (ht : t ∈ Icc a z) => e t (ha.trans_le ht.1)
    obtain ⟨c,hc',he⟩ := mvt haz ee
    have hb := before_zero ha ga ha' de ee hp' c hc'
    have hc0 := ha.trans hc'.1
    have hz0 := ha.trans haz
    have hc1 := hc'.2.le.trans hzb
    have hl : k^2 * c^j * g c * (z-a) ≤ k^2 * b^j * b * b := by
      have hg := increase hc'.1 ga (fun x hx => de x (Icc_subset_Icc_right hc'.2.le hx))
        (fun x hx => hp' x ⟨hx.1,hx.2.trans hc'.2⟩)
      have hc2 := hb.trans hzb
      have hz2 := sub_le_self z ha.le |>.trans hzb
      have hz1 := sub_pos.mpr haz
      have hb0 := hz0.trans_le hzb
      gcongr
    have hz2 : z^j * h z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hz.2
    rw [ha',mul_one,neg_mul] at he
    linarith
  exact fun r hr => ⟨increase hr.1 ga (fun x hx => d x (ha.trans_le hx.1))
    (fun x hx => hp x ⟨hx.1.le,hx.2.le.trans hr.2⟩),hp r ⟨hr.1.le,hr.2⟩⟩
end Sharp
end Passive
end
