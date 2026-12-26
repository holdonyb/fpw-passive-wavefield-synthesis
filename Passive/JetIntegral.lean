import Passive.Collar
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Transfer of every ordered partial derivative under convolution. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
namespace Passive
namespace Runge
variable {n : ℕ} {K : Set (Point n)} {k : ℝ}
open Complex (I)

variable {m : ℕ} {f g : Point n → ℂ}

theorem finite_jet (n m : ℕ) : Finite (JetIndex n m) := by
  let e : JetIndex n m → Σ i : Fin (m+1), List.Vector (Fin n) i.val :=
    fun a => ⟨⟨a.val.length,Nat.lt_succ_of_le a.property⟩,a.val,rfl⟩
  refine Finite.of_injective e ?_
  intro a b h
  exact Subtype.ext (congrArg (fun x : Σ i : Fin (m+1), List.Vector (Fin n) i.val =>
    x.2.val) h)

theorem jet_contDiff (l : List (Fin n)) (p : ℕ) (hf : ContDiff ℝ (p+l.length : ℕ) f) :
    ContDiff ℝ p (iteratedDirectionalDerivative l f) := by
  induction l generalizing p with
  | nil => simpa [iteratedDirectionalDerivative] using hf
  | cons i l ih =>
    have h : ContDiff ℝ (p+1+l.length : ℕ) f := by
      rwa [show p+1+l.length = p+(i::l).length by simp; omega]
    have h' := ih (p+1) h
    push_cast at h'
    exact direction_smooth h' i

theorem jet_cont (hf : ContDiff ℝ m f) {l : List (Fin n)} (hl : l.length ≤ m) :
    Continuous (iteratedDirectionalDerivative l f) := by
  have h := jet_contDiff (f := f) l 0 (hf.of_le (by simpa using hl))
  simpa using h.continuous

theorem jet_compact (hf : HasCompactSupport f) (l : List (Fin n)) :
    HasCompactSupport (iteratedDirectionalDerivative l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact direction_compact ih i

theorem jet_support (l : List (Fin n)) (f : Point n → ℂ) :
    tsupport (iteratedDirectionalDerivative l f) ⊆ tsupport f := by
  induction l with
  | nil => exact Subset.rfl
  | cons i l ih =>
    exact (tsupport_comp_subset (g := fun A : Point n →L[ℝ] ℂ => A (Pi.single i 1))
      rfl (fderiv ℝ (iteratedDirectionalDerivative l f))).trans
        ((tsupport_fderiv_subset ℝ).trans ih)

theorem differentiable_reflect (hf : ContDiff ℝ 1 f) (x y : Point n) :
    DifferentiableAt ℝ (fun z => f (x-z)) y :=
  (hf.differentiable one_ne_zero _).comp y ((hasFDerivAt_id y).const_sub x).differentiableAt

theorem derivative_reflect (hf : ContDiff ℝ 1 f) (x : Point n) (i : Fin n) :
    directionalDerivative i (fun z => f (x-z)) = fun z =>
      -directionalDerivative i f (x-z) := by
  funext z
  have h := ((hf.differentiable one_ne_zero (x-z)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).const_sub x)).fderiv
  unfold directionalDerivative
  simp only [Function.comp_def] at h
  rw [h]
  simp

def conv (g f : Point n → ℂ) (x : Point n) : ℂ :=
  ∫ y, g y * f (x-y)

theorem conv_integrable (hg : Continuous g) (hc : HasCompactSupport g)
    (hf : Continuous f) (x : Point n) : Integrable (fun y => g y * f (x-y)) := by
  have h : Continuous (fun y => f (x-y)) := hf.comp (continuous_const.sub continuous_id)
  exact (hg.mul h).integrable_of_hasCompactSupport (hc.mul_right (f' := fun y => f (x-y)))

theorem conv_derivative (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hf : ContDiff ℝ 1 f) (x : Point n) (i : Fin n) :
    conv g (directionalDerivative i f) x = conv (directionalDerivative i g) f x := by
  have h : ContDiff ℝ 1 (fun z => f (x-z)) := hf.comp (contDiff_const.sub contDiff_id)
  have h₁ := conv_integrable (direction_cont hg i) (direction_compact hc i) hf.continuous x
  have h₂ := ((hg.continuous.mul (direction_cont h i)).integrable_of_hasCompactSupport
    (μ := volume) (hc.mul_right (f' := directionalDerivative i (fun z => f (x-z)))))
  have hv := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := g) (g := fun z => f (x-z)) (μ := volume) (v := Pi.single i 1)
    h₁ h₂ (conv_integrable hg.continuous hc hf.continuous x)
    (fun y _ => hg.differentiable one_ne_zero y) (fun y _ => differentiable_reflect hf x y)
  change (∫ y, g y * directionalDerivative i (fun z => f (x-z)) y) =
    -conv (directionalDerivative i g) f x at hv
  simpa only [derivative_reflect hf, mul_neg, integral_neg, neg_inj, conv] using hv


theorem conv_jet (l : List (Fin n)) (hg : ContDiff ℝ l.length g)
    (hc : HasCompactSupport g) (hf : ContDiff ℝ l.length f) (x : Point n) :
    conv g (iteratedDirectionalDerivative l f) x =
    conv (iteratedDirectionalDerivative l.reverse g) f x := by
  induction l generalizing g with
  | nil => rfl
  | cons i l ih =>
    have hf' : ContDiff ℝ (1+l.length : ℕ) f := by
      rwa [Nat.add_comm, ← List.length_cons (a := i)]
    have h₁ : ContDiff ℝ 1 (iteratedDirectionalDerivative l f) := by
      simpa using jet_contDiff l 1 hf'
    have h₂ : ContDiff ℝ 1 g := hg.of_le (by simp)
    have hg' : ContDiff ℝ l.length (directionalDerivative i g) :=
      direction_smooth (m := l.length) (by simpa using hg) i
    change conv g (directionalDerivative i (iteratedDirectionalDerivative l f)) x = _
    rw [conv_derivative h₂ hc h₁, ih hg' (direction_compact hc i) (hf.of_le (by simp))]
    simp [iteratedDirectionalDerivative, List.foldr_append]

theorem uniform_jet_radius (hf : ContDiff ℝ m f) (hc : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : JetIndex n m, ∀ x y : Point n, ‖y‖ < r →
      ‖iteratedDirectionalDerivative a.val f (x-y) -
        iteratedDirectionalDerivative a.val f x‖ < ε := by
  letI := finite_jet n m
  suffices h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a : JetIndex n m, ∀ x y : Point n, ‖y‖ < r →
      ‖iteratedDirectionalDerivative a.val f (x-y) -
        iteratedDirectionalDerivative a.val f x‖ < ε by
    obtain ⟨r,hr,hh⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and h).exists
    exact ⟨r,hr,hh⟩
  apply eventually_all.mpr
  intro a
  have hu := (jet_compact hc a.val).uniformContinuous_of_continuous (jet_cont hf a.property)
  obtain ⟨r,hr,hh⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  filter_upwards [Ioc_mem_nhdsGT hr] with s hs
  intro x y hy
  rw [← dist_eq_norm]
  apply hh
  rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
  exact hy.trans_le hs.2

end Runge
end Passive
end
