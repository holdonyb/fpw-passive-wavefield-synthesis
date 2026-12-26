import Passive.RelData

/-! Uniform plane-wave asymptotics of a translated outgoing pole on each bounded
receiver region. The radial scale absorbs the leading outgoing oscillation. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open Optic
variable {B : ℝ}

/-- Separate the bounded-receiver phase from the outgoing radial oscillation. -/
lemma pole_plane_factor (R : Radial n k) {x y : Point n} (hy : 0 < euclidean y)
    (hx : 0 < euclidean (x-y)) :
    outgoingScale n k (euclidean y) * pole R y x =
      amp n (euclidean y) (euclidean (x-y)) * cis k (pathErr x y) *
      (outgoingScale n k (euclidean (x-y)) * pole R y x) * planeWave k (-ray y) x := by
  have ha : amp n (euclidean y) (euclidean (x-y)) *
      ((euclidean (x-y) ^ spread n : ℝ) : ℂ) = ((euclidean y ^ spread n : ℝ) : ℂ) := by
    rw [amp, ← Complex.ofReal_mul, Real.div_rpow hy.le hx.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne']
  have hp : cis k (pathErr x y) * cis (-k) (euclidean (x-y)) * planeWave k (-ray y) x =
      cis (-k) (euclidean y) := by
    rw [planeCis, cisNeg, cisNeg, ← cisAdd, ← cisAdd, pathErr,
      show dot (-ray y) x = -dot (ray y) x by simp [dot,Finset.sum_neg_distrib]]
    congr 1
    ring
  rw [outgoingScale, outgoingScale, ← ha, ← hp]
  ring

/-- The error tends to zero even if the source direction and receiver both move. -/
lemma pole_plane_moving (R : Radial n k) {ι : Type*} {l : Filter ι} {x y : ι → Point n}
    (hy : Tendsto (fun i => euclidean (y i)) l atTop)
    (hx : ∀ᶠ i in l, euclidean (x i) ≤ B) :
    Tendsto (fun i => ‖outgoingScale n k (euclidean (y i)) * pole R (y i) (x i) -
      R.c * planeWave k (-ray (y i)) (x i)‖) l (𝓝 0) := by
  have hr := ((receiver_ratio hy hx).rpow_const (p := spread n) (.inl one_ne_zero)).ofReal
  have hp := ((cisCont k).tendsto 0).comp (correction_lim hy hx)
  have hf := receiver_far hy hx
  have ht := (hr.mul hp).mul (R.far.comp hf)
  rw [Real.one_rpow, Complex.ofReal_one, cisZero, one_mul, one_mul] at ht
  have hz := (ht.sub_const R.c).norm
  rw [sub_self, norm_zero] at hz
  apply hz.congr'
  filter_upwards [hy.eventually (eventually_gt_atTop 0),
    hf.eventually (eventually_gt_atTop 0)] with i hi hi'
  rw [pole_plane_factor R hi hi', ← sub_mul, norm_mul, planeNorm, mul_one]
  rfl

theorem pole_plane_error (R : Radial n k) {d : Point n} (hd : dot d d = 1)
    (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ x : Point n, euclidean x ≤ B →
      ‖outgoingScale n k r * pole R (r • d) x - R.c * planeWave k (-d) x‖ < ε := by
  let A := ℝ × {x : Point n // euclidean x ≤ B}
  let l := comap (fun p : A => p.1) atTop
  let y (p : A) := p.1 • d
  let x (p : A) := p.2.val
  have hp : Tendsto (fun p : A => p.1) l atTop := tendsto_comap
  have he (r : ℝ) (hr : 0 < r) : euclidean (r • d) = r := by
    rw [escale, abs_of_pos hr, show euclidean d = 1 from ue ⟨d,hd⟩, mul_one]
  have hy : Tendsto (fun p => euclidean (y p)) l atTop := by
    apply hp.congr'
    filter_upwards [hp.eventually (eventually_gt_atTop 0)] with p h
    exact (he p.1 h).symm
  have hx : ∀ᶠ p in l, euclidean (x p) ≤ B := Eventually.of_forall fun p => p.2.property
  have h := (pole_plane_moving R hy hx).eventually_lt_const hε
  filter_upwards [eventually_comap.mp h, eventually_gt_atTop 0] with r hr hr'
  intro z hz
  have ht := hr (r,⟨z,hz⟩) rfl
  have hd' : ray (r • d) = d := by rw [ray, he r hr', inv_smul_smul₀ hr'.ne']
  simpa only [y, x, he r hr', hd'] using ht

theorem pole_plane_uniform (R : Radial n k) {d : Point n} (hd : dot d d = 1) (B : ℝ) :
    TendstoUniformlyOn (fun r : ℝ => fun x => outgoingScale n k r * pole R (r • d) x)
      (fun x => R.c * planeWave k (-d) x) atTop (region n B) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [pole_plane_error R hd B hε] with r hr
  intro x hx
  rw [dist_comm, dist_eq_norm]
  exact hr x hx

end Conservation
end Passive
end
