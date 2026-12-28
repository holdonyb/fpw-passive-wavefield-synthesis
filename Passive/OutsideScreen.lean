import Passive.PhysicalGap
import Passive.BallSpacing

/-! Outgoing representation outside a fixed screen, for any radiating exterior field. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Size
open Physical Physical.Layer
open Cavity Conservation Conservation.Outer Boundary Sharp Closure Equal
variable {n : ℕ} {k : ℝ}
variable {t a b : ℝ} {u : Point n → ℂ} {y : Point n}

lemma square_out (ha : 0 < a) (hab : a < b) (hy : b < euclidean y) :
    y ∉ tsupport (square a b (0 : Point n)) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [econt.continuousAt.eventually (lt_mem_nhds hy)] with x hx
  exact square_outer ha hab (by simpa using (le_of_lt hx))

lemma square_cut (ha : 0 < a) (hab : a < b) (ht : t < a) :
    Cut (region n t) {x | euclidean x < b+1} (square a b 0) := by
  refine ⟨square_c1 _ _ _,square_compact ha hab _,?_,
    fun x hx => square_one ha hab (lt_of_le_of_lt hx ht)⟩
  intro x hx
  exact lt_of_le_of_lt (le_of_not_gt fun h => square_out ha hab h hx) (lt_add_one _)

theorem outside_screen (R : Radial n k) (hn : 2 ≤ n) (hk : 0 < k)
    (ha : 0 < a) (hab : a < b) (ht : t < a)
    (hu : ∀ x, t < euclidean x → Regular k u x) (ho : Radiates k u)
    (hy : b+1 < euclidean y) :
    L a b u (pole R y) = (mass n : ℂ) * u y := by
  classical
  let C := region n t
  let K := region n (b+1)
  let V := {z : Point n | euclidean z < b+1}
  let U : Set (Point n) := univ
  have hC : C ⊆ K := fun x hx =>
    (show euclidean x ≤ t from hx).trans (by linarith : t ≤ b+1)
  have hV : IsOpen V := isOpen_lt econt continuous_const
  have hU : IsOpen (U ∩ Cᶜ) := isOpen_univ.inter (regcompact n t).isClosed.isOpen_compl
  have hu' (z) (hz : z ∈ U ∩ Cᶜ) := hu z (lt_of_not_ge hz.2)
  have h2 : ContDiffOn ℝ 2 u (U ∩ Cᶜ) := fun x hx => (twice (hu' x hx)).contDiffWithinAt
  have he : HelmholtzEquation k u (U ∩ Cᶜ) := fun x hx => (hu' x hx).pde
  obtain ⟨p,hp⟩ := make_cut (regcompact n (b+1)) isOpen_univ (subset_univ _)
  let q := square a b (0 : Point n)
  have hq : Cut C V q := square_cut ha hab ht
  have hp1 := hp.supports h2 hU (fun _ h => ⟨h.1,fun hx => h.2 (hC hx)⟩)
  have hq1 := hq.supports h2 hU (fun x h => ⟨mem_univ x,h.2⟩)
  have hone (z) (hz : z ∈ V) := hp.one z (show euclidean z ≤ b+1 from le_of_lt hz)
  let m := (mass n : ℂ)⁻¹
  let F := fun z => -m * screened R p u z
  let Q := fun z => m * screened R q u z
  have hc (z) (hz : z ∈ V) (hz' : z ∉ tsupport q) : u z = F z + Q z :=
    screen_compare R hn hp hq hC (subset_univ _) hone hU h2 he hz hz'
  let g := V.piecewise F (fun z => u z + (-1) * Q z)
  have hgo (x : Point n) (hx : x ∉ tsupport q) :
      g =ᶠ[𝓝 x] fun z => u z + (-1) * Q z := by
    filter_upwards [hq.compact.isClosed.isOpen_compl.eventually_mem hx] with z hz
    by_cases hv : z ∈ V
    · rw [show g z = F z from piecewise_eq_of_mem _ _ _ hv,hc z hv hz]
      ring
    exact piecewise_eq_of_notMem _ _ _ hv
  have hg (x) : Regular k g x := by
    by_cases hx : x ∈ V
    · have hh : Regular k F x := (hp1.regular R (off_band (hone x hx))).mul _
      exact hh.congr ((hV.eventually_mem hx).mono fun z hz => piecewise_eq_of_mem _ _ _ hz)
    · have hx' : x ∉ tsupport q := fun hh => hx (hq.supp hh)
      have hx'' : t < euclidean x := by
        have : b+1 ≤ euclidean x := le_of_not_gt hx
        linarith
      have hh : Regular k Q x := (hq1.regular R (fun h => hx' (band_sub q h))).mul _
      exact ((hu x hx'').add (hh.mul (-1))).congr (hgo x hx')
  have hrad : Radiates k g := rad_transfer
    (ho.add (radiating_mul (radiating_mul (hq1.radiating R) m) (-1)))
    ((off_compact hq.compact).mono hgo)
  have hy0 := all_space_vanish hn hk (fun z _ => (twice (hg z)).contDiffWithinAt)
    (fun z _ => (hg z).pde) hrad.sommerfeld y
  rw [(hgo y (square_out ha hab (by linarith))).eq_of_nhds,neg_one_mul,← sub_eq_add_neg,
    sub_eq_zero] at hy0
  rw [← neg_inj,← L_anti,← screened_L,hy0]
  unfold Q m q
  rw [mul_inv_cancel_left₀ (mass_ne hn)]
end Size
end Passive
end
