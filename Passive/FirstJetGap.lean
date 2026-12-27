import Passive.Dilation

/-! Quantitative separation from every global solution, stable in first jets. -/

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

variable {e : ℝ}

lemma off_coordinates (v : Point n → ℂ) (x y : Point n) :
    D y v x = ∑ i, y i • directionalDerivative i v x := by
  unfold D
  conv_lhs => arg 2; rw [← unit_expansion y]
  rw [map_sum]
  simp only [map_smul, directionalDerivative, Runge.unitAxis]

lemma off_bound (hm : 1 ≤ m) (hx : x ∈ K) (hy : euclidean y ≤ b)
    (h : CmError K (⟨u⟩ : JetField n m) ⟨v⟩ e) :
    ‖D y u x - D y v x‖ ≤ n * b * e := by
  rw [off_coordinates, off_coordinates, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have he : (∑ _i : Fin n, b * e) = n * b * e := by simp [mul_assoc]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) he.le
  have hv : ‖directionalDerivative i u x - directionalDerivative i v x‖ < e :=
    h.2 ⟨[i],hm⟩ x hx
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ((Beam.coor y i).trans hy) hv.le (norm_nonneg _) ((enn _).trans hy)

lemma positive_of_near {z w : ℂ} {s : ℝ} (h : ‖z - w‖ < s) (hw : s ≤ w.re) : 0 < z.re := by
  rw [norm_sub_rev] at h
  have he := (Complex.re_le_norm (w - z)).trans_lt h
  rw [Complex.sub_re] at he
  linarith

/-- One strict C¹ error threshold excludes every entire solution and every
higher order. The comparison field need only be C¹ at points of K. -/
theorem growth_gap (hn : 2 ≤ n) (hk : 0 < k) (hK : IsCompact K) (hy : y ∈ filled K)
    (hB : ∀ x ∈ filled K, euclidean x ≤ b) (hsmall : k * b < Real.pi / 2)
    (hv : ∀ x ∈ K, ContDiffAt ℝ 1 v x)
    (h₀ : ∀ z ∈ K, 0 < (v z).re) (h₁ : ∀ z ∈ K, 0 < (D (z-y) v z).re) :
    ∃ e : ℝ, 0 < e ∧ ∀ u : Point n → ℂ, ContDiff ℝ 2 u → HelmholtzEquation k u univ →
      ∀ m : ℕ, 1 ≤ m → ¬ CmError K (⟨u⟩ : JetField n m) ⟨v⟩ e := by
  have hs : ContinuousOn v K := fun z hz => (hv z hz).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fderiv ℝ v) K :=
    fun z hz => ((hv z hz).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hf : ContinuousOn (fun z => D (z-y) v z) K :=
    hd.clm_apply (continuous_id.sub continuous_const).continuousOn
  obtain ⟨a,ha,ha'⟩ := margin hK (Complex.continuous_re.comp_continuousOn hs) h₀
  obtain ⟨c,hc,hc'⟩ := margin hK (Complex.continuous_re.comp_continuousOn hf) h₁
  obtain ⟨r,hr,hr'⟩ := ebound (hK.image (f := fun z => z-y)
    (continuous_id.sub continuous_const))
  obtain ⟨s,hs',hs₀⟩ := exists_pos_mul_lt hc ((n : ℝ)*r)
  refine ⟨min a s,lt_min ha hs',?_⟩
  intro u hu he m hm hm'
  refine no_growth hn hk hK hy hB hsmall hu he (fun z hz => ?_) (fun z hz => ?_)
  · exact positive_of_near ((cm_error_controls_values hm' z hz).trans_le (min_le_left _ _))
      (ha' z hz)
  · have hzr := hr' _ (mem_image_of_mem _ hz)
    have hcl := off_bound hm hz (show euclidean (z-y) ≤ r from hzr) hm'
    apply positive_of_near _ (hc' z hz)
    exact lt_of_le_of_lt (hcl.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)))
      hs₀
end Sharp
end Passive
end
