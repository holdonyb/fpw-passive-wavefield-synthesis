import Passive.RelData

/-! Regularity under complex conjugation, and far-field bounds for a pole and
its conjugate at an arbitrary fixed centre. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open scoped ComplexConjugate
variable {v : Point n → ℂ} {x : Point n}

/-- Real directional derivatives commute with conjugation, including where the
totalized Fréchet derivative is zero. -/
lemma conjugate_D (v : Point n → ℂ) (x d : Point n) :
    D d (fun z => conj (v z)) x = conj (D d v x) := by
  change fderiv ℝ (Complex.conjCLE ∘ v) x d = _
  rw [Complex.conjCLE.comp_fderiv]
  rfl

lemma conjugate_directional (i : Fin n) (v : Point n → ℂ) :
    directionalDerivative i (fun z => conj (v z)) =
      (fun z => conj (directionalDerivative i v z)) :=
  funext fun z => conjugate_D v z (Pi.single i 1)

lemma conjugate_operator (k : ℝ) (v : Point n → ℂ) (x : Point n) :
    HelmholtzOperator k (fun z => conj (v z)) x = conj (HelmholtzOperator k v x) := by
  simp [HelmholtzOperator, laplacian, secondDirectionalDerivative, conjugate_directional]

lemma conjugate_regular (hv : Regular k v x) : Regular k (fun z => conj (v z)) x := by
  refine ⟨Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp x hv.smooth, ?_⟩
  rw [conjugate_operator, hv.pde, map_zero]

lemma WaveBound.conj (hv : WaveBound v) : WaveBound (fun z => conj (v z)) := by
  obtain ⟨C,hC,B,hB⟩ := hv
  refine ⟨C,hC,B,fun y hy => ?_⟩
  rw [conjugate_D, Complex.norm_conj, Complex.norm_conj]
  exact hB y hy

/-- Replacing the distance from a fixed pole by the distance from the origin
in the amplitude rescaling leaves the limiting norm unchanged. -/
lemma shifted_scale_norm {g : ℝ → ℂ} {a : ℂ}
    (h : Tendsto (fun r => outgoingScale n k r * g r) atTop (𝓝 a)) (y : Point n) :
    Tendsto (fun x => euclidean x ^ spread n * ‖g (euclidean (x-y))‖)
      (infinityE n) (𝓝 ‖a‖) := by
  have hy : ∀ᶠ _ : Point n in infinityE n, euclidean y ≤ euclidean y :=
    Eventually.of_forall fun _ => le_rfl
  have hf := farSub (x := id) (z := fun _ => y) goFar hy
  have hr := (farRatio (x := id) (z := fun _ => y) goFar hy).rpow_const
    (p := spread n) (.inl one_ne_zero)
  have ht := hr.mul (h.comp hf).norm
  rw [Real.one_rpow, one_mul] at ht
  apply ht.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with x hx
  simp only [id_eq, Function.comp_apply] at hx ⊢
  rw [norm_mul, scaleNorm _ _ (enn _), Real.div_rpow (enn _) hx.le,
    ← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne']

theorem pole_bound (R : Radial n k) (y : Point n) : WaveBound (pole R y) := by
  let C := ‖R.c‖ + ‖I * k * R.c‖ + 1
  have hc : 0 < C := by unfold C; positivity
  have hc₁ : ‖R.c‖ < C := by unfold C; linarith [norm_nonneg (I * k * R.c)]
  have hc₂ : ‖I * k * R.c‖ < C := by unfold C; linarith [norm_nonneg R.c]
  have hf := farSub (x := id) (z := fun _ => y) (B := euclidean y) goFar
    (Eventually.of_forall fun _ => le_rfl)
  refine ⟨C,hc,farCriterion.mp ?_⟩
  filter_upwards [(shifted_scale_norm R.far y).eventually_le_const hc₁,
    (shifted_scale_norm R.farD y).eventually_le_const hc₂,
    goFar.eventually (eventually_gt_atTop 0),
    hf.eventually (eventually_gt_atTop 0)] with x hu hv hx hxy
  change 0 < euclidean (x-y) at hxy
  refine ⟨hu, le_trans ?_ hv⟩
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (enn _) _)
  rw [pole_d R hxy, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((cs _ _).trans (by rw [rayLen hxy, rayLen hx, one_mul]))

theorem conjugate_pole_bound (R : Radial n k) (y : Point n) :
    WaveBound (fun z => conj (pole R y z)) :=
  (pole_bound R y).conj

end Conservation
end Passive
end
