import Passive.HoleRadius

/-! Value closure on a complete shell implies continuation through its core. -/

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

lemma L_anti (a b : ℝ) (u v : Point n → ℂ) : L a b u v = -L a b v u := by
  rw [L,L,← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by unfold pairFlux; ring

lemma screened_L (R : Radial n k) :
    -screened R (square a b 0) u y = L a b (pole R y) u := by
  rw [L_anti,Cavity.screened,L]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by rw [square_flux,zero_flux]

lemma square_one (ha : 0 < a) (hab : a < b) (hy : euclidean y < a) :
    square a b 0 =ᶠ[𝓝 y] fun _ => 1 := by
  filter_upwards [econt.continuousAt.eventually (gt_mem_nhds hy)] with z hz
  exact square_inner ha hab (by simpa using (le_of_lt hz))

lemma band_square (ha : 0 < a) (hab : a < b) :
    band (square a b (0:Point n)) ⊆ shell n a b := by
  intro z hz
  refine ⟨le_of_not_gt (fun h => off_band (square_one ha hab h) hz),?_⟩
  by_contra! h
  refine off_band (a := 0) ?_ hz
  filter_upwards [econt.continuousAt.eventually (lt_mem_nhds h)] with w hw
  exact square_outer ha hab (by simpa using (le_of_lt hw))

lemma packet_square (R : Radial n k) (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b)
    (A : WavePacket n) (hy : euclidean y < a) :
    L a b (pole R y) (Runge.packet A k) = (mass n : ℂ) * Runge.packet A k y := by
  rw [← screened_L]
  exact screen_green R hn isOpen_univ (mem_univ _) (square_c1 _ _ _)
    (square_compact ha hab _) (subset_univ _) (square_one ha hab hy)
    (fun x hx => ⟨(Runge.packet_contDiff A k 2).contDiffAt, Runge.packet_pde A k _ x hx⟩)

lemma limit_square (R : Radial n k) (hn : 2 ≤ n) (hk : 0 < k) (ha : 0 < a) (hab : a < b)
    (ho : IsOpen U) (hs : shell n a b ⊆ U) (hu : ContDiffOn ℝ 2 u U)
    (he : HelmholtzEquation k u U) (hy : euclidean y < a) (hyU : y ∈ U)
    (h : ByPackets k U (⟨u⟩ : JetField n m)) :
    L a b (pole R y) u = (mass n : ℂ) * u y := by
  have hp : ShellSmooth a b (pole R y) := fun z hz =>
    twice (pole_regular R ((sub_pos.mpr (hy.trans_le hz.1)).trans_le (elower _ _)))
  have hu' : ShellSmooth a b u := fun z hz => hu.contDiffAt (ho.mem_nhds (hs hz))
  apply eq_of_forall_dist_le
  intro e he'
  obtain ⟨δ,hδ,hL⟩ := L_uniform ha hab hp (half_pos he')
  obtain ⟨η,hη,hC⟩ := interior_control hn hk 1 (shell_compact n a b) ho hs hδ
  have hm := norm_pos_iff.mpr (mass_ne (n := n) hn)
  obtain ⟨A,hA⟩ := h _ (lt_min hη (div_pos (half_pos he') hm))
  have hP := Runge.packet_contDiff A k 2
  have hP' : ContDiffOn ℝ 2 (Runge.packet A k) U := hP.contDiffOn
  have hcl := hC _ _ hP' ((Runge.packet_contDiff A k 1).contDiffOn) (Runge.packet_pde A k U)
    hu (hu.of_le (by norm_num)) he
    (fun x hx => (cm_error_controls_values hA x hx).trans_le (min_le_left _ _))
  have h1 := hL _ _ (fun _ _ => hP.contDiffAt) hu' hcl
  have h2 := (cm_error_controls_values hA y hyU).trans_le (min_le_right _ _)
  rw [packet_square R hn ha hab A hy, norm_sub_rev] at h1
  rw [dist_eq_norm]
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((mass n : ℂ) * Runge.packet A k y) _).trans
  rw [← mul_sub, norm_mul]
  exact (add_lt_add h1 ((lt_div_iff₀' hm).mp h2)).le.trans (add_halves e).le

/-- Value approximation on a shell forces an entire extension of any classical
exterior field. No bounds on the packet coefficients are required. -/
theorem through_shell (hn : 2 ≤ n) (hk : 0 < k) (ht : 0 < t) (htr : t < r)
    (hu : ContDiffOn ℝ 2 u {x | t < euclidean x})
    (he : HelmholtzEquation k u {x | t < euclidean x})
    (h : ByPackets k (shell n t r) (⟨u⟩ : JetField n m)) :
    ∃ f : Point n → ℂ, (∀ x, Regular k f x) ∧ EqOn f u {x | t < euclidean x} := by
  obtain ⟨a,hta,har⟩ := exists_between htr
  obtain ⟨b,hab,hbr⟩ := exists_between har
  have ha := ht.trans hta
  let R := RadialKernel.build hn hk
  let V := {x : Point n | t < euclidean x}
  let B := {x : Point n | euclidean x < a}
  let U := V ∩ {x : Point n | euclidean x < r}
  have hV : IsOpen V := isOpen_lt continuous_const econt
  have hB : IsOpen B := isOpen_lt econt continuous_const
  have hU : IsOpen U := hV.inter (isOpen_lt econt continuous_const)
  have hUV : U ⊆ V := inter_subset_left
  have hsub : U ⊆ shell n t r := fun _ hz =>
    ⟨le_of_lt hz.1,le_of_lt hz.2⟩
  have hs : shell n a b ⊆ U := fun _ hz =>
    ⟨hta.trans_le hz.1,hz.2.trans_lt hbr⟩
  have h' : ByPackets k U (⟨u⟩ : JetField n m) := by
    intro e he'
    obtain ⟨A,hA⟩ := h e he'
    exact ⟨A,hA.1,fun i x hx => hA.2 i x (hsub hx)⟩
  let w (z : Point n) := -(mass n : ℂ)⁻¹ * Cavity.screened R (square a b 0) u z
  have hw : Supports (square a b 0) u := ⟨square_c1 _ _ _, square_compact ha hab _,
    fun z hz => hu.contDiffAt (hV.mem_nhds (hUV (hs (band_square ha hab hz))))⟩
  have hmatch (z : Point n) (hz : z ∈ B) (hz' : z ∈ V) : w z = u z := by
    have hf := limit_square R hn hk ha hab hU hs (hu.mono hUV) (fun y hy => he y (hUV hy))
      hz ⟨hz',lt_trans hz har⟩ h'
    unfold w
    rw [neg_mul,← mul_neg,screened_L,hf,inv_mul_cancel_left₀ (mass_ne hn)]
  classical
  let f := B.piecewise w u
  have hf : EqOn f u V := by
    intro z hz
    by_cases hb : z ∈ B
    · exact (piecewise_eq_of_mem _ _ _ hb).trans (hmatch z hb hz)
    · exact piecewise_eq_of_notMem _ _ _ hb
  refine ⟨f,?_,hf⟩
  intro z
  by_cases hb : z ∈ B
  · have hn' : z ∉ band (square a b 0) := off_band (square_one ha hab hb)
    apply ((hw.regular R hn').mul (-(mass n : ℂ)⁻¹)).congr
    exact (hB.eventually_mem hb).mono fun x hx => piecewise_eq_of_mem _ _ _ hx
  · have hz : z ∈ V := hta.trans_le (not_lt.mp hb)
    apply (classical_regular hn R hV hu he hz).congr
    exact (hV.eventually_mem hz).mono fun _ hx => hf hx
end Sharp
end Passive
end
