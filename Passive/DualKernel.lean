import Passive.Paired

/-! Spherical integral operators and their transposes. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

variable (S : SphereData n)

abbrev Kernel (n : ℕ) := C(Sph n × Sph n,ℂ)

def flip (K : Kernel n) : Kernel n := K.comp ContinuousMap.prodSwap

@[simp] lemma flip_apply (K : Kernel n) (x y : Sph n) : flip K (x,y) = K (y,x) := rfl

def dual (f g : Density n) : ℂ := ∫ u, f u * g u ∂S.μ

lemma dual_comm (f g : Density n) : dual S f g = dual S g f := by
  simp only [dual,mul_comm]

lemma dual_add (f g h : Density n) : dual S (f + g) h = dual S f h + dual S g h := by
  simp only [dual, ContinuousMap.add_apply,add_mul]
  exact integral_add (cInt S (f.continuous.mul h.continuous))
    (cInt S (g.continuous.mul h.continuous))

lemma dual_add_right (f g h : Density n) : dual S f (g+h) = dual S f g + dual S f h := by
  rw [dual_comm,dual_add,dual_comm S g,dual_comm S h]

lemma dual_sub (f g h : Density n) : dual S (f - g) h = dual S f h - dual S g h := by
  simp only [dual, ContinuousMap.sub_apply,sub_mul]
  exact integral_sub (cInt S (f.continuous.mul h.continuous))
    (cInt S (g.continuous.mul h.continuous))

lemma dual_sub_right (f g h : Density n) : dual S f (g-h) = dual S f g - dual S f h := by
  rw [dual_comm,dual_sub,dual_comm S g,dual_comm S h]

lemma dual_bound (f g : Density n) : ‖dual S f g‖ ≤ ‖f‖*‖g‖ := by
  apply probNorm
  intro v
  rw [norm_mul]
  exact mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _) (by positivity) (by positivity)

def applyK (K : Kernel n) (f : Density n) : Density n :=
  ∫ y, f y • (flip K).curry y ∂S.μ

lemma applyK_eval (K : Kernel n) (f : Density n) (x : Sph n) :
    applyK S K f x = ∫ y, f y * K (x,y) ∂S.μ := by
  rw [applyK,ContinuousMap.integral_apply (cInt S (f.continuous.smul (flip K).curry.continuous))]
  rfl

lemma applyK_sub (K : Kernel n) (f g : Density n) :
    applyK S K f - applyK S K g = applyK S K (f-g) := by
  rw [applyK,applyK,← integral_sub (cInt S (f.continuous.smul (flip K).curry.continuous))
    (cInt S (g.continuous.smul (flip K).curry.continuous))]
  simp only [applyK,ContinuousMap.sub_apply,sub_smul]

lemma applyK_diff (K L : Kernel n) (f : Density n) :
    applyK S (K-L) f = applyK S K f - applyK S L f := by
  ext x
  have hk : Continuous (fun y => f y * K (x,y)) := by fun_prop
  have hl : Continuous (fun y => f y * L (x,y)) := by fun_prop
  simp only [ContinuousMap.sub_apply,applyK_eval,mul_sub,integral_sub (cInt S hk) (cInt S hl)]

lemma applyK_bound (K : Kernel n) {δ : ℝ} (h : ∀ x y, ‖K (x,y)‖ ≤ δ)
    (f g : Density n) : ‖applyK S K f - applyK S K g‖ ≤ δ * ‖f-g‖ := by
  rw [applyK_sub]
  by_cases hn : Nonempty (Sph n)
  · have hd := (norm_nonneg _).trans (h hn.some hn.some)
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    rw [applyK_eval]
    apply probNorm
    intro y
    rw [norm_mul,mul_comm]
    exact mul_le_mul (h x y) ((f-g).norm_coe_le_norm y) (by positivity) hd
  · haveI : IsEmpty (Sph n) := not_nonempty_iff.mp hn
    have : f = g := by ext x; exact isEmptyElim x
    simp [this,applyK]

lemma applyK_dual (K : Kernel n) (f g : Density n) :
    dual S (applyK S K f) g = dual S f (applyK S (flip K) g) := by
  letI := S.prob
  let F := fun x y : Sph n => f y * K (x,y) * g x
  have h : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have hi := h.integrable_of_hasCompactSupport (μ := S.μ.prod S.μ)
    (HasCompactSupport.of_compactSpace _)
  simp only [dual,applyK_eval,← integral_mul_const,← integral_const_mul,flip_apply]
  refine (integral_integral_swap (f := F) hi).trans ?_
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  unfold F
  ring
end Boundary
end Passive
end
