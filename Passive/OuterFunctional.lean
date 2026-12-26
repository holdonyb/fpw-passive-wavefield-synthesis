import Passive.GreenAnnulus

/-! Continuity in the values and first coordinate derivatives on the closed
shell, with linearity on smooth tests and finite wave packets. -/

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

/-- Bilinear shell functional, with the first entry held fixed. -/
def L (a b : ℝ) (u v : Point n → ℂ) : ℂ := ∫ x, pairFlux a b u v x

abbrev ShellSmooth (a b : ℝ) (v : Point n → ℂ) : Prop :=
  ∀ x ∈ shell n a b, ContDiffAt ℝ 2 v x

lemma twice (h : Regular k v x) : ContDiffAt ℝ 2 v x :=
  h.smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))

lemma D_coordinates (v : Point n → ℂ) (x : Point n) :
    D x v x = ∑ i, x i • directionalDerivative i v x := by
  unfold D
  conv_lhs => arg 2; rw [← unit_expansion x]
  rw [map_sum]
  simp only [map_smul, directionalDerivative, Runge.unitAxis]

lemma D_bound (hx : x ∈ shell n a b)
    (h : CmError (shell n a b) (⟨v⟩ : JetField n 1) ⟨w⟩ δ) :
    ‖D x v x - D x w x‖ ≤ n * b * δ := by
  rw [D_coordinates, D_coordinates, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have he : (∑ _i : Fin n, b * δ) = n * b * δ := by
    simp [mul_assoc]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) he.le
  have hv : ‖directionalDerivative i v x - directionalDerivative i w x‖ < δ :=
    h.2 ⟨[i],by simp⟩ x hx
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ((Beam.coor x i).trans hx.2) hv.le (norm_nonneg _) ((enn _).trans hx.2)

def kernel (a b : ℝ) (u : Point n → ℂ) (x : Point n) : ℝ :=
  ‖slope a b x‖ * (‖D x u x‖ + ‖u x‖ * (n * b))

lemma kernel_integrable (ha : 0 < a) (hab : a < b) (hu : ShellSmooth a b u) :
    Integrable (kernel a b u) := by
  have hK := shell_compact n a b
  have he : Continuous (kernel a b u) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ shell n a b
    · have hd : ContinuousAt (fun x => D x u x) z :=
        ((hu z hz).fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_id
      exact (slope_cont n a b).continuousAt.norm.mul
        (hd.norm.add ((hu z hz).continuousAt.norm.mul continuousAt_const))
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw
    simp [kernel,slope_vanishes ha hab hw]
  exact he.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun _ hx => by
    simp [kernel,slope_vanishes ha hab hx])

lemma pair_bound (ha : 0 < a) (hab : a < b) (u : Point n → ℂ)
    (h : CmError (shell n a b) (⟨v⟩ : JetField n 1) ⟨w⟩ δ) (x : Point n) :
    ‖pairFlux a b u v x - pairFlux a b u w x‖ ≤ kernel a b u x * δ := by
  by_cases hx : x ∈ shell n a b
  · have h0 : ‖v x - w x‖ ≤ δ := (cm_error_controls_values h x hx).le
    have h1 := D_bound hx h
    have he : pairFlux a b u v x - pairFlux a b u w x =
        (slope a b x : ℂ) * ((v x - w x) * D x u x - u x * (D x v x - D x w x)) := by
      unfold pairFlux
      ring
    rw [he, norm_mul, Complex.norm_real, kernel, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, add_mul, mul_assoc, mul_comm ‖D x u x‖]
    exact add_le_add (mul_le_mul_of_nonneg_right h0 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  · simp [pairFlux,kernel,slope_vanishes ha hab hx]

lemma L_error (ha : 0 < a) (hab : a < b) (hu : ShellSmooth a b u)
    (hv : ShellSmooth a b v) (hw : ShellSmooth a b w)
    (h : CmError (shell n a b) (⟨v⟩ : JetField n 1) ⟨w⟩ δ) :
    ‖L a b u v - L a b u w‖ ≤ (∫ x, kernel a b u x) * δ := by
  rw [L, L, ← integral_sub (pair_integrable ha hab hu hv) (pair_integrable ha hab hu hw),
    ← integral_mul_const]
  exact norm_integral_le_of_norm_le ((kernel_integrable ha hab hu).mul_const δ)
    (Eventually.of_forall (pair_bound ha hab u h))

lemma L_uniform (ha : 0 < a) (hab : a < b) (hu : ShellSmooth a b u) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v w : Point n → ℂ, ShellSmooth a b v → ShellSmooth a b w →
      CmError (shell n a b) (⟨v⟩ : JetField n 1) ⟨w⟩ δ → ‖L a b u v - L a b u w‖ < ε := by
  let M := ∫ x, kernel a b u x
  let δ := ε / (|M| + 1)
  have ht : 0 < δ := by unfold δ; positivity
  refine ⟨δ, ht, fun v w hv hw h => (L_error ha hab hu hv hw h).trans_lt ?_⟩
  refine (mul_lt_mul_of_pos_right ((le_abs_self M).trans_lt (lt_add_one _)) ht).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity)

lemma L_scale (ha : 0 < a) (hab : a < b) (u : Point n → ℂ)
    (hv : ShellSmooth a b v) (z : ℂ) :
    L a b u (fun x => z * v x) = z * L a b u v := by
  rw [L, L, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ shell n a b
  · rw [pairFlux, pairFlux, dmul z ((hv x hx).differentiableAt (by norm_num))]
    ring
  · simp [pairFlux,slope_vanishes ha hab hx]

lemma L_sum (ha : 0 < a) (hab : a < b) (hu : ShellSmooth a b u)
    {ι : Type*} {F : ι → Point n → ℂ} (s : Finset ι)
    (hF : ∀ i ∈ s, ShellSmooth a b (F i)) :
    L a b u (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, L a b u (F i) := by
  have hi (i : ι) (h : i ∈ s) := pair_integrable ha hab hu (hF i h)
  unfold L
  rw [← integral_finsetSum s hi]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ shell n a b
  · have hd : D x (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, D x (F i) x := by
      unfold D
      rw [fderiv_fun_sum (A := F) (fun i hi => (hF i hi x hx).differentiableAt (by norm_num)),
        sum_apply]
    simp only [pairFlux,hd, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  · simp [pairFlux,slope_vanishes ha hab hx]

lemma L_packet_zero (ha : 0 < a) (hab : a < b) (hu : ShellSmooth a b u)
    (hplane : ∀ d : Point n, dot d d = 1 → L a b u (planeWave k d) = 0)
    (A : WavePacket n) : L a b u (Runge.packet A k) = 0 := by
  let F (i : Fin A.count) (x : Point n) := A.amplitude i * planeWave k (A.direction i) x
  have hs (i : Fin A.count) : ShellSmooth a b (planeWave k (A.direction i)) :=
    fun _ _ => (planeWave_contDiff k _).contDiffAt
  have hF (i : Fin A.count) (_ : i ∈ Finset.univ) : ShellSmooth a b (F i) :=
    fun x hx => contDiffAt_const.mul (hs i x hx)
  rw [show Runge.packet A k = fun x => ∑ i, F i x from rfl, L_sum ha hab hu _ hF]
  apply Finset.sum_eq_zero
  intro i _
  rw [show F i = fun x => A.amplitude i * planeWave k (A.direction i) x from rfl,
    L_scale ha hab u (hs i), hplane _ (A.unit i), mul_zero]

end Outer
end Conservation
end Passive
end
