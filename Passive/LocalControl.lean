import Passive.Synthesis

/-! Interior control at arbitrary scales and centers, using the established
packet estimate on a fixed smaller convolution ball. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n m : ℕ} {k : ℝ} {d : Point n} {K : Set (Point n)}

open Physical.Layer.Interior
variable {r ε : ℝ} {x : Point n}

lemma small_probe (hn : 2 ≤ n) (k : ℝ) (hr : 0 < r) :
    ∃ P : Probe n k, P.R ≤ r := by
  let u := axis hn
  have hc := Complex.continuous_re.comp (planeWave_contDiff (-k) u.val).continuous
  have h : ∀ᶠ x in 𝓝 (0:Point n), 0 < (planeWave (-k) u.val x).re :=
    continuousAt_const.eventually_lt hc.continuousAt (by simp [planeWave,dot])
  obtain ⟨s,hs,hp⟩ := Metric.mem_nhds_iff.mp h
  let a := min s r
  have ha := lt_min hs hr
  have hsq := sq_pos_of_pos ha
  let b : ContDiffBump (0:ℝ) := ⟨a^2/2,a^2,half_pos hsq,half_lt_self hsq⟩
  refine ⟨⟨probe b,a,multiplier (probe b) k u.val,ha,
    probe_nonzero b ha rfl (fun _ hx => hp (ball_subset_ball (min_le_left _ _) hx)),
    probe_smooth b,probe_compact b ha rfl,?_,?_⟩,min_le_right _ _⟩
  · exact closure_minimal ((probe_support b ha rfl).trans ball_subset_closedBall)
      isClosed_closedBall
  · intro v hv
    exact multiplier_constant (probe_smooth b 0).continuous
      (fun x y he => by rw [probe,probe,he]) k hv u.property

lemma outside_ball (hn : 2 ≤ n) (x : Point n) (hr : 0 < r) :
    IsConnected (closedBall x r)ᶜ := by
  have h := (outside_connected hn hr).image (fun y : Point n => x + y)
    (continuous_const.add continuous_id).continuousOn
  have he : (fun y : Point n => x+y) '' (closedBall 0 r)ᶜ = (closedBall x r)ᶜ := by
    ext y
    simp only [mem_image,mem_compl_iff,mem_closedBall,dist_eq_norm,sub_zero]
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa using hz
    · exact fun hy => ⟨y-x,hy,by abel⟩
  rwa [he] at h

lemma local_packet (hn : 2 ≤ n) (hk : 0 < k) (m : ℕ) (hr : 0 < r)
    {U : Set (Point n)} (hU : IsOpen U) (hsub : closedBall x r ⊆ U)
    (f : Point n → ℂ) (hf₂ : ContDiffOn ℝ 2 f U) (hfm : ContDiffOn ℝ m f U)
    (hf : HelmholtzEquation k f U) (hε : 0 < ε) :
    ∃ A : WavePacket n, CmError (closedBall x r) (⟨Runge.packet A k⟩ : JetField n m) ⟨f⟩ ε := by
  let T : HelmholtzTarget n m k := ⟨closedBall x r,U,f,
    ⟨x,mem_closedBall_self hr.le⟩,isCompact_closedBall _ _,hsub,hU,hf₂,hfm,
    outside_ball hn x hr,hf⟩
  obtain ⟨A,hA⟩ := Runge.approximation hn hk (axis hn) T hε
  refine ⟨Runge.prependIncident A (axis hn),hε,?_⟩
  intro a y hy
  have he := hA.2 a y hy
  unfold JetField.jet at he
  rw [Runge.output_eq] at he
  exact he

/-- A local estimate on compact subsets of any open patch, with a fixed
error threshold valid for the entire compact set and all tested derivatives. -/
theorem interior_control (hn : 2 ≤ n) (hk : 0 < k) (m : ℕ) (hK : IsCompact K)
    {U : Set (Point n)} (hU : IsOpen U) (hsub : K ⊆ U) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f g : Point n → ℂ,
      ContDiffOn ℝ 2 f U → ContDiffOn ℝ m f U → HelmholtzEquation k f U →
      ContDiffOn ℝ 2 g U → ContDiffOn ℝ m g U → HelmholtzEquation k g U →
      (∀ x ∈ U, ‖f x - g x‖ < δ) → CmError K (⟨f⟩ : JetField n m) ⟨g⟩ ε := by
  obtain ⟨r,hr,h⟩ := hK.exists_cthickening_subset_open hU hsub
  obtain ⟨P,hP⟩ := small_probe hn k hr
  obtain ⟨η,hη,he⟩ := packet_estimate P m (half_pos hε)
  let δ := min (η/4) (ε/4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ' : δ ≤ η/4 := min_le_left _ _
  have hδ'' : δ ≤ ε/4 := min_le_right _ _
  refine ⟨δ,hδ,?_⟩
  intro f g hf₂ hfm hf hg₂ hgm hg hfg
  refine ⟨hε,?_⟩
  intro a x hx
  have hs : closedBall x r ⊆ U := (closedBall_subset_cthickening hx _).trans h
  obtain ⟨A,hA⟩ := local_packet hn hk m hr hU hs f hf₂ hfm hf hδ
  obtain ⟨C,hC⟩ := local_packet hn hk m hr hU hs g hg₂ hgm hg hδ
  have hv (z : Point n) (hz : z ∈ closedBall x r) :
      ‖Runge.packet A k z - Runge.packet C k z‖ ≤ η := by
    have ha : ‖Runge.packet A k z - f z‖ < δ := cm_error_controls_values hA z hz
    have hc : ‖Runge.packet C k z - g z‖ < δ := cm_error_controls_values hC z hz
    rw [norm_sub_rev] at hc
    have ht := hfg z (hs hz)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f z) _).trans ?_
    linarith [norm_sub_le_norm_sub_add_norm_sub (f z) (g z) (Runge.packet C k z)]
  have ha := hA.2 a x (mem_closedBall_self hr.le)
  have hc := hC.2 a x (mem_closedBall_self hr.le)
  have hw (y : Point n) (hy : y ∈ closedBall (0:Point n) P.R) : x-y ∈ closedBall x r := by
    rw [mem_closedBall,dist_zero_right] at hy
    rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact hy.trans hP
  have hmid := he A C x (fun y hy => hv _ (hw y hy)) a
  simp only [JetField.jet] at ha hc ⊢
  rw [norm_sub_rev] at ha
  refine (norm_sub_le_norm_sub_add_norm_sub _ (iteratedDirectionalDerivative a.val
    (Runge.packet A k) x) _).trans_lt ?_
  linarith [norm_sub_le_norm_sub_add_norm_sub
    (iteratedDirectionalDerivative a.val (Runge.packet A k) x)
    (iteratedDirectionalDerivative a.val (Runge.packet C k) x)
    (iteratedDirectionalDerivative a.val g x)]

end Conservation
end Passive
end
