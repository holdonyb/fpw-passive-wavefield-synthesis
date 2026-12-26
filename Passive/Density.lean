import Passive.PacketCalculus
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! A constructive proof of the discrete Herglotz interface for every requested jet order. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
namespace Passive
namespace Runge
variable {n : ℕ} {K : Set (Point n)} {k : ℝ}
open Complex (I)

variable {m : ℕ} {f g w : Point n → ℂ} {ε : ℝ}

def bump (b : ContDiffBump (0 : Point n)) (x : Point n) : ℂ := b.normed volume x

theorem bump_smooth (b : ContDiffBump (0 : Point n)) (m : ℕ) :
    ContDiff ℝ m (bump b) :=
  Complex.ofRealCLM.contDiff.comp (b.contDiff_normed (n := m))

theorem bump_compact (b : ContDiffBump (0 : Point n)) : HasCompactSupport (bump b) :=
  (b.hasCompactSupport_normed (μ := volume)).comp_left (g := Complex.ofReal) Complex.ofReal_zero

theorem bump_support (b : ContDiffBump (0 : Point n)) :
    tsupport (bump b) ⊆ closedBall 0 b.rOut := by
  rw [← b.tsupport_normed_eq (μ := volume)]
  exact tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero _

theorem integral_bump (b : ContDiffBump (0 : Point n)) : ∫ x, bump b x = 1 := by
  simp only [bump,integral_complex_ofReal,b.integral_normed,Complex.ofReal_one]

theorem norm_integral_bump (b : ContDiffBump (0 : Point n)) : ∫ x, ‖bump b x‖ = 1 := by
  simp only [bump,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (b.nonneg_normed _)]
  exact b.integral_normed

theorem conv_error (hw : Continuous w) (hc : HasCompactSupport w)
    (hf : Continuous f) (hg : Continuous g) (x : Point n)
    (he : ∀ y ∈ tsupport w, ‖f (x-y) - g (x-y)‖ ≤ ε) :
    ‖conv w f x - conv w g x‖ ≤ (∫ y, ‖w y‖) * ε := by
  rw [conv, conv, ← integral_sub (conv_integrable hw hc hf x) (conv_integrable hw hc hg x),
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le
    ((hw.integrable_of_hasCompactSupport hc).norm.mul_const ε)
  filter_upwards with y
  rw [← mul_sub,norm_mul]
  by_cases hy : w y = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_left (he y (subset_tsupport w (Function.mem_support.mpr hy)))
    (norm_nonneg _)

theorem bump_error (b : ContDiffBump (0 : Point n)) (hf : Continuous f)
    (x : Point n) (he : ∀ y, ‖y‖ ≤ b.rOut → ‖f (x-y) - f x‖ ≤ ε) :
    ‖conv (bump b) f x - f x‖ ≤ ε := by
  have h := conv_error (w := bump b) (g := fun _ => f x)
    (bump_smooth b 0).continuous (bump_compact b) hf continuous_const x
    (fun y hy => he y (by simpa [mem_closedBall] using bump_support b hy))
  simpa only [conv, integral_mul_const, integral_bump, one_mul, norm_integral_bump] using h

theorem smooth_error (b : ContDiffBump (0 : Point n)) (hf : ContDiff ℝ m f)
    (hg : ContDiff ℝ m g) (x : Point n) (a : JetIndex n m)
    (he : ∀ y, ‖y‖ ≤ b.rOut → ‖f (x-y) - g (x-y)‖ ≤ ε) :
    ‖conv (bump b) (iteratedDirectionalDerivative a.val f) x -
      conv (bump b) (iteratedDirectionalDerivative a.val g) x‖ ≤
        (∫ y, ‖iteratedDirectionalDerivative a.val.reverse (bump b) y‖) * ε := by
  have hm : (a.val.length : WithTop ℕ∞) ≤ m := by exact_mod_cast a.property
  rw [conv_jet a.val (bump_smooth _ _) (bump_compact b) (hf.of_le hm),
    conv_jet a.val (bump_smooth _ _) (bump_compact b) (hg.of_le hm)]
  apply conv_error (jet_cont (bump_smooth b _) le_rfl) (jet_compact (bump_compact b) _)
    hf.continuous hg.continuous x
  intro y hy
  apply he
  simpa [mem_closedBall] using bump_support b (jet_support _ _ hy)


theorem choose_eta (b : ContDiffBump (0 : Point n)) (m : ℕ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ a : JetIndex n m,
      (∫ y, ‖iteratedDirectionalDerivative a.val.reverse (bump b) y‖) * η < ε := by
  letI := finite_jet n m
  let g (a : JetIndex n m) := ∫ y, ‖iteratedDirectionalDerivative a.val.reverse (bump b) y‖
  obtain ⟨M,hM⟩ := Finite.bddAbove_range g
  have hm : 0 < |M|+1 := by positivity
  refine ⟨ε/(|M|+1), div_pos hε hm, fun a => ?_⟩
  have hle : g a < |M|+1 := (hM (mem_range_self a)).trans_lt
    ((le_abs_self M).trans_lt (lt_add_one _))
  exact (mul_lt_mul_of_pos_right hle (div_pos hε hm)).trans_eq (mul_div_cancel₀ _ hm.ne')

theorem approximation (hn : 2 ≤ n) (hk : 0 < k) (d : Direction n)
    (T : HelmholtzTarget n m k) (hε : 0 < ε) :
    ∃ A : WavePacket n, CmError T.carrier (A.output k d.val m) T.jets ε := by
  obtain ⟨F⟩ := exists_cutoff T
  let j : Fin n := ⟨0,by omega⟩
  obtain ⟨δ,hδ,hv⟩ := visible_collar T.carrier_compact
    T.complement_connected.isPreconnected j (operator_compact k F.compact).isCompact F.disjoint
  have hhalf := half_pos hε
  obtain ⟨r,hr,hsmall⟩ := uniform_jet_radius F.smooth F.compact hhalf
  let s := min δ (r/2)
  have hs : 0 < s := lt_min hδ (half_pos hr)
  let b : ContDiffBump (0 : Point n) := ⟨s/2,s,half_pos hs,half_lt_self hs⟩
  obtain ⟨η,hη,hbound⟩ := choose_eta b m hhalf
  letI := isCompact_iff_compactSpace.mp (T.carrier_compact.cthickening (r := δ))
  obtain ⟨A,hA⟩ := packet_values (cthickening δ T.carrier) hk F.two F.compact hv hη
  refine ⟨withIncident (averaged A k (bump b)) d,hε,?_⟩
  intro a x hx
  change ‖iteratedDirectionalDerivative a.val
    ((withIncident (averaged A k (bump b)) d).output k d.val m).value x -
    iteratedDirectionalDerivative a.val T.field x‖ < ε
  rw [withIncident_eq, averaged_packet _ _ (bump_smooth b 0).continuous (bump_compact b),
    ← (iterated_congr (F.near x hx) a.val).eq_of_nhds]
  have he (y : Point n) (hy : ‖y‖ ≤ b.rOut) : ‖packet A k (x-y) - F.field (x-y)‖ ≤ η := by
    have hyδ := hy.trans (show b.rOut ≤ δ from min_le_left _ _)
    exact (hA _ (mem_cthickening_of_dist_le (x-y) x δ _ hx (by
      rw [dist_self_sub_left]; exact hyδ))).le
  have h₁ := (smooth_error b (packet_contDiff A k m) F.smooth x a he).trans_lt (hbound a)
  have h₂ := bump_error b (jet_cont F.smooth a.property) x
    (fun y hy => (hsmall a x y (hy.trans_lt
      (show b.rOut < r from (min_le_right _ _).trans_lt (half_lt_self hr)))).le)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add_of_lt_of_le h₁ h₂).trans_eq (add_halves ε))

/-- All dimensions, jet orders and connected-complement compact targets.
The density input is constructed without any scattering existence premise. -/
def herglotz (hn : 2 ≤ n) (m : ℕ) : HerglotzApproximation n m where
  approximation := fun _ hk d hd T _ hε => approximation hn hk ⟨d,hd⟩ T hε

end Runge
end Passive
end
