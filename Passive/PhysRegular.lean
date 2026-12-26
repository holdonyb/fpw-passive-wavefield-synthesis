import Passive.PhysGeometry
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Local Helmholtz calculus and commutation with directional differentiation. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

def D (v : Point n) (f : Point n → ℂ) (x : Point n) : ℂ :=
  fderiv ℝ f x v

structure Regular (k : ℝ) (f : Point n → ℂ) (x : Point n) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  pde : HelmholtzOperator k f x = 0

variable {x : Point n} {f g : Point n → ℂ}

theorem dsmooth (hf : ContDiffAt ℝ ∞ f x) (v : Point n) :
    ContDiffAt ℝ ∞ (D v f) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem dif (hf : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ f x :=
  hf.differentiableAt (by simp)

theorem dcongr (he : f =ᶠ[𝓝 x] g) (v : Point n) :
    D v f =ᶠ[𝓝 x] D v g := by
  filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
  rw [D,D,hy]

theorem dcomm (hf : ContDiffAt ℝ ∞ f x) (v w : Point n) :
    D v (D w f) x = D w (D v f) x := by
  have h := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold D
  rw [fderiv_clm_apply h (differentiableAt_const _),
    fderiv_clm_apply h (differentiableAt_const _)]
  simpa using hf.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) v w

theorem op_d (hf : ContDiffAt ℝ ∞ f x)
    (hnear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (v : Point n) :
    HelmholtzOperator k (D v f) x = D v (HelmholtzOperator k f) x := by
  let e : Fin n → Point n := Runge.unitAxis
  have hd (i : Fin n) : DifferentiableAt ℝ (fun y => D (e i) (D (e i) f) y) x :=
    dif (dsmooth (dsmooth hf _) _)
  have hh (i : Fin n) : D (e i) (D (e i) (D v f)) x = D v (D (e i) (D (e i) f)) x := by
    have he : D (e i) (D v f) =ᶠ[𝓝 x] D v (D (e i) f) :=
      hnear.mono fun _ h => dcomm h _ _
    rw [(dcongr he (e i)).eq_of_nhds, dcomm (dsmooth hf _)]
  have hsum : DifferentiableAt ℝ (fun y => ∑ i, D (e i) (D (e i) f) y) x :=
    DifferentiableAt.fun_sum fun i _ => hd i
  change (∑ i, D (e i) (D (e i) (D v f)) x) + (k : ℂ)^2 * D v f x =
    fderiv ℝ (fun y => (∑ i, D (e i) (D (e i) f) y) + (k : ℂ)^2 * f y) x v
  rw [fderiv_fun_add hsum ((dif hf).const_mul _), fderiv_const_mul (dif hf),
    fderiv_fun_sum (A := fun i y => D (e i) (D (e i) f) y) (fun i _ => hd i)]
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul,hh]
  rfl

theorem Regular.d (h : ∀ᶠ y in 𝓝 x, Regular k f y) (v : Point n) :
    Regular k (D v f) x := by
  have hf := h.self_of_nhds.smooth
  refine ⟨dsmooth hf v,?_⟩
  rw [op_d hf (h.mono fun _ hy => hy.smooth)]
  have e : HelmholtzOperator k f =ᶠ[𝓝 x] fun _ => 0 := h.mono fun _ hy => hy.pde
  rw [(dcongr e v).eq_of_nhds]
  simp [D]

theorem Regular.congr (h : Regular k f x) (e : g =ᶠ[𝓝 x] f) : Regular k g x :=
  ⟨h.smooth.congr_of_eventuallyEq e,(Runge.operator_congr k e).trans h.pde⟩

theorem eventually_diff (h : ContDiffAt ℝ ∞ f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  have hd : ContDiffAt ℝ 1 f x := h.of_le (by simp)
  exact (hd.eventually (by simp)).mono fun _ ht => ht.differentiableAt one_ne_zero

theorem dplus (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (v : Point n) : D v (fun y => f y + g y) x = D v f x + D v g x := by
  rw [D, fderiv_fun_add hf hg,add_apply]
  rfl

theorem dmul (a : ℂ) (hf : DifferentiableAt ℝ f x) (v : Point n) :
    D v (fun y => a * f y) x = a * D v f x := by
  rw [D, fderiv_const_mul hf,smul_apply,smul_eq_mul]
  rfl

theorem Regular.add (hf : Regular k f x) (hg : Regular k g x) :
    Regular k (fun y => f y + g y) x := by
  refine ⟨hf.smooth.add hg.smooth,?_⟩
  have h (v : Point n) : D v (D v (fun y => f y + g y)) x =
      D v (D v f) x + D v (D v g) x := by
    have he : D v (fun y => f y + g y) =ᶠ[𝓝 x] fun y => D v f y + D v g y :=
      ((eventually_diff hf.smooth).and (eventually_diff hg.smooth)).mono fun _ h =>
        dplus h.1 h.2 v
    rw [(dcongr he v).eq_of_nhds,dplus (dif (dsmooth hf.smooth v)) (dif (dsmooth hg.smooth v))]
  have hl : laplacian (fun y => f y + g y) x = laplacian f x + laplacian g x := by
    unfold laplacian
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => h (Runge.unitAxis i)
  unfold HelmholtzOperator
  rw [hl,mul_add,add_add_add_comm]
  exact (congrArg₂ (·+·) hf.pde hg.pde).trans (zero_add _)

theorem Regular.mul (hf : Regular k f x) (a : ℂ) :
    Regular k (fun y => a * f y) x := by
  refine ⟨contDiffAt_const.mul hf.smooth,?_⟩
  have h (v : Point n) : D v (D v (fun y => a * f y)) x = a * D v (D v f) x := by
    have he : D v (fun y => a * f y) =ᶠ[𝓝 x] fun y => a * D v f y :=
      (eventually_diff hf.smooth).mono fun _ h => dmul a h v
    rw [(dcongr he v).eq_of_nhds,dmul a (dif (dsmooth hf.smooth v))]
  have hl : laplacian (fun y => a * f y) x = a * laplacian f x := by
    unfold laplacian
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => h (Runge.unitAxis i)
  unfold HelmholtzOperator
  rw [hl,mul_left_comm ((k:ℂ)^2) a,← mul_add]
  exact mul_eq_zero_of_right a hf.pde

theorem zeroReg : Regular k (fun _ : Point n => 0) x := by
  exact ⟨contDiffAt_const, by
    unfold HelmholtzOperator laplacian secondDirectionalDerivative directionalDerivative
    simp⟩

theorem Regular.sum {ι : Type*} {F : ι → Point n → ℂ} (s : Finset ι)
    (h : ∀ i ∈ s, Regular k (F i) x) : Regular k (fun y => ∑ i ∈ s, F i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zeroReg (k := k) (x := x))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Layer
end Physical
end Passive
end
