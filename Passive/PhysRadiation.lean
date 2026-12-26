import Passive.PhysAverage

/-! Uniform Sommerfeld estimates for translated poles, dipoles and continuous layers. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

variable {ι : Type*} {l : Filter ι} {B : ℝ} {x z : ι → Point n}

theorem vanMul {f g : ι → ℂ} (hf : ∀ᶠ i in l, ‖f i‖ ≤ B)
    (hg : Tendsto g l (𝓝 0)) : Tendsto (fun i => f i * g i) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hg ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun i => B * ‖g i‖) l (𝓝 0) by simpa using hg.const_mul B)
  filter_upwards [hf] with i hi
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

theorem vanDiv {f g : ι → ℝ} (hf : ∀ᶠ i in l, |f i| ≤ B)
    (hg : Tendsto g l atTop) : Tendsto (fun i => f i / g i) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_nhds (x := B) |>.div_atTop hg)
  filter_upwards [hf,hg.eventually (eventually_gt_atTop 0)] with i hi hp
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right hi hp.le

theorem ratioOne {f g : ι → ℝ} (h : ∀ᶠ i in l, |f i - g i| ≤ B)
    (hg : Tendsto g l atTop) : Tendsto (fun i => f i / g i) l (𝓝 1) := by
  have hv : Tendsto (fun i => (f i - g i) / g i + 1) l (𝓝 1) := by
    simpa using (vanDiv (f := fun i => f i-g i) h hg).add_const 1
  apply hv.congr'
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with i hi
  rw [sub_div,div_self hi.ne',sub_add_cancel]

theorem farSub (hx : Tendsto (fun i => euclidean (x i)) l atTop)
    (hz : ∀ᶠ i in l, euclidean (z i) ≤ B) :
    Tendsto (fun i => euclidean (x i-z i)) l atTop := by
  apply Filter.tendsto_atTop.mpr
  intro a
  filter_upwards [hz,hx.eventually (eventually_ge_atTop (a+B))] with i h₁ h₂
  exact le_trans (by linarith : a ≤ euclidean (x i) - euclidean (z i)) (elower _ _)

theorem farRatio (hx : Tendsto (fun i => euclidean (x i)) l atTop)
    (hz : ∀ᶠ i in l, euclidean (z i) ≤ B) :
    Tendsto (fun i => euclidean (x i) / euclidean (x i-z i)) l (𝓝 1) := by
  apply ratioOne (B := B) _ (farSub hx hz)
  filter_upwards [hz] with i hi
  rw [abs_sub_comm]
  exact (ediff _ _).trans hi

theorem rayself {y : Point n} (h : 0 < euclidean y) : dot y (ray y) = euclidean y := by
  rw [Runge.dot_comm,rayEval,← euclidean_sq,sq,mul_div_cancel_right₀ _ h.ne']

theorem rayAlign (hx : Tendsto (fun i => euclidean (x i)) l atTop)
    (hz : ∀ᶠ i in l, euclidean (z i) ≤ B) :
    Tendsto (fun i => dot (ray (x i-z i)) (ray (x i))) l (𝓝 1) := by
  have hv := vanDiv (B := B) (f := fun i => dot (z i) (ray (x i))) (by
    filter_upwards [hx.eventually (eventually_gt_atTop 0),hz] with i hp h
    apply (cs _ _).trans
    rw [rayLen hp,mul_one]
    exact h) (farSub hx hz)
  have h := (farRatio hx hz).sub hv
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with i hp
  rw [rayEval,dotMinus,rayself hp,sub_div]

theorem scaleChange {f : ι → ℂ} (hx : Tendsto (fun i => euclidean (x i)) l atTop)
    (hz : ∀ᶠ i in l, euclidean (z i) ≤ B)
    (h : Tendsto (fun i => outgoingScale n k (euclidean (x i-z i)) * f i) l (𝓝 0)) :
    Tendsto (fun i => outgoingScale n k (euclidean (x i)) * f i) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  have hp := (farRatio hx hz).rpow_const (p := spread n) (.inl one_ne_zero)
  have ht := hp.mul h
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [(farSub hx hz).eventually (eventually_gt_atTop 0)] with i hi
  rw [norm_mul,norm_mul,scaleNorm _ _ (enn _),scaleNorm _ _ (enn _),
    Real.div_rpow (enn _) hi.le,← mul_assoc,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hi _).ne']

variable (R : Radial n k)

theorem farSlope : Tendsto (fun r : ℝ => outgoingScale n k r * slope R r) atTop (𝓝 0) := by
  have ht := R.farD.mul (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  simpa only [slope,div_eq_mul_inv,mul_assoc,Complex.ofReal_inv,Complex.ofReal_zero,mul_zero] using ht

theorem farDD : Tendsto (fun r : ℝ => outgoingScale n k r *
    (deriv (deriv R.f) r - slope R r)) atTop (𝓝 (I*k*(I*k*R.c))) := by
  have hi := ((R.far.const_mul (-(k:ℂ)^2))).sub ((farSlope R).const_mul (n:ℂ))
  have he : -((k:ℂ)^2) * R.c - (n:ℂ) * 0 = I*k*(I*k*R.c) := by
    linear_combination -((k:ℂ)^2*R.c) * Complex.I_sq
  rw [he] at hi
  apply hi.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  unfold slope
  linear_combination -outgoingScale n k r * R.ode r hr

def Emits (k : ℝ) (x : ι → Point n) (F : ι → Point n → ℂ) (l : Filter ι) : Prop :=
  Tendsto (fun i => rad k (F i) (x i)) l (𝓝 0)

theorem Emits.add {F G : ι → Point n → ℂ}
    (hF : Emits k x F l) (hG : Emits k x G l)
    (hf : ∀ᶠ i in l, Regular k (F i) (x i)) (hg : ∀ᶠ i in l, Regular k (G i) (x i)) :
    Emits k x (fun i y => F i y + G i y) l := by
  unfold Emits at *
  have h := hF.add hG
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [hf,hg] with i h₁ h₂
  unfold rad
  rw [dplus (dif h₁.smooth) (dif h₂.smooth)]
  ring

theorem Emits.mul {F : ι → Point n → ℂ}
    (hF : Emits k x F l) (hf : ∀ᶠ i in l, Regular k (F i) (x i)) (a : ℂ) :
    Emits k x (fun i y => a * F i y) l := by
  unfold Emits at *
  have h := hF.const_mul a
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [hf] with i hi
  unfold rad
  rw [dmul a (dif hi.smooth)]
  ring

theorem emitsPole (hx : Tendsto (fun i => euclidean (x i)) l atTop)
    (hz : ∀ᶠ i in l, euclidean (z i) ≤ B) : Emits k x (fun i => pole R (z i)) l := by
  have hr := farSub hx hz
  have h := ((rayAlign hx hz).ofReal.mul (R.farD.comp hr)).sub
    ((R.far.comp hr).const_mul (I*k))
  rw [Complex.ofReal_one,one_mul,sub_self] at h
  apply scaleChange hx hz
  apply h.congr'
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply,pole_d R hi,pole]
  ring

theorem emitsDip (u : ι → Sph n) (hx : Tendsto (fun i => euclidean (x i)) l atTop)
    (hz : ∀ᶠ i in l, euclidean (z i) ≤ B) :
    Emits k x (fun i => D (u i).val (pole R (z i))) l := by
  have hr := farSub hx hz
  have h := ((rayAlign hx hz).ofReal.mul ((farDD R).comp hr)).sub
    ((R.farD.comp hr).const_mul (I*k))
  rw [Complex.ofReal_one,one_mul,sub_self] at h
  have hb : ∀ᶠ i in l, ‖(dot (ray (x i-z i)) (u i).val : ℂ)‖ ≤ 1 := by
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (cs _ _).trans (by rw [rayLen hi,ue,mul_one])
  have ha : ∀ᶠ i in l, ‖(dot (u i).val (ray (x i)) : ℂ)‖ ≤ 1 := by
    filter_upwards [hx.eventually (eventually_gt_atTop 0)] with i hi
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (cs _ _).trans (by rw [rayLen hi,ue,mul_one])
  have hv := (vanMul hb h).add (vanMul ha ((farSlope R).comp hr))
  rw [add_zero] at hv
  apply scaleChange hx hz
  apply hv.congr'
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply,pole_dd R hi,pole_d R hi]
  ring

theorem rimBound (b : Ball n) (u : Sph n) :
    euclidean (rim b u.val) ≤ euclidean b.center + b.radius := by
  have h := etri b.center (b.radius • u.val)
  rwa [escale,ue,mul_one,abs_of_pos b.radius_pos] at h

theorem farOutside (b : Ball n) (hx : Tendsto (fun i => euclidean (x i)) l atTop) :
    ∀ᶠ i in l, x i ∈ outside b :=
  (farSub hx (z := fun _ => b.center) (B := euclidean b.center)
    (Eventually.of_forall fun _ => le_rfl)).eventually (eventually_gt_atTop b.radius)

theorem freeEmits (b : Ball n) (u : ι → Sph n)
    (hx : Tendsto (fun i => euclidean (x i)) l atTop) :
    Emits k x (fun i => free R b (u i).val) l := by
  have hb := farOutside b hx
  have hr := Eventually.of_forall (f := l) fun i => rimBound b (u i)
  have hc : ∀ᶠ _i in l, euclidean b.center ≤ euclidean b.center :=
    Eventually.of_forall fun _ => le_rfl
  have hd := (emitsDip R u hx hr).mul
    (hb.mono fun i hi => dip_regular R (rimAway hi (u i)) _) (dipWt n b.radius)
  have hm := (emitsPole R hx hr).mul
    (hb.mono fun i hi => pole_regular R (rimAway hi (u i))) (monoWt n b.radius)
  have ho := (emitsPole R hx (z := fun _ => b.center) hc).mul
    (hb.mono fun _ hi => pole_regular R (b.radius_pos.trans hi)) (centWt R b.radius)
  exact (hd.add hm (hb.mono fun i hi => (dip_regular R (rimAway hi (u i)) _).mul _)
    (hb.mono fun i hi => (pole_regular R (rimAway hi (u i))).mul _)).add ho
    (hb.mono fun i hi => ((dip_regular R (rimAway hi (u i)) _).mul _).add
      ((pole_regular R (rimAway hi (u i))).mul _))
    (hb.mono fun _ hi => (pole_regular R (b.radius_pos.trans hi)).mul _)

def infinityE (n : ℕ) : Filter (Point n) := comap euclidean atTop

theorem goFar : Tendsto (euclidean : Point n → ℝ) (infinityE n) atTop := tendsto_comap

theorem farCriterion {P : Point n → Prop} :
    (∀ᶠ y in infinityE n, P y) ↔ ∃ A : ℝ, ∀ y, A ≤ euclidean y → P y := by
  rw [infinityE,eventually_comap,eventually_atTop]
  exact ⟨fun ⟨a,h⟩ => ⟨a,fun y hy => h _ hy y rfl⟩,
    fun ⟨a,h⟩ => ⟨a,fun b hb y he => h y (he.symm ▸ hb)⟩⟩

theorem farUniform {α : Type*} {P : Point n → α → Prop}
    (h : ∀ᶠ p in comap (fun p : Point n × α => euclidean p.1) atTop, P p.1 p.2) :
    ∀ᶠ y in infinityE n, ∀ a, P y a := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (eventually_comap.mp h)
  exact farCriterion.mpr ⟨A,fun y hy a => hA _ hy (y,a) rfl⟩

structure Radiates (k : ℝ) (f : Point n → ℂ) : Prop where
  smooth : ∀ᶠ y in infinityE n, Regular k f y
  limit : Tendsto (rad k f) (infinityE n) (𝓝 0)

theorem Radiates.sommerfeld {f : Point n → ℂ} (h : Radiates k f) : Sommerfeld n k f := by
  intro ε hε
  obtain ⟨A,hA⟩ := farCriterion.mp (Metric.tendsto_nhds.mp h.limit ε hε)
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),fun y hy => ?_⟩
  have he := hA y ((le_max_right _ _).trans hy)
  rw [dist_zero_right,rad,norm_mul,scaleNorm _ _ (enn _)] at he
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (enn _) _)]
  exact he

theorem Radiates.add {f g : Point n → ℂ} (hf : Radiates k f) (hg : Radiates k g) :
    Radiates k (fun y => f y + g y) :=
  ⟨(hf.smooth.and hg.smooth).mono fun _ h => h.1.add h.2,
    Emits.add (x := id) (F := fun _ => f) (G := fun _ => g) hf.limit hg.limit hf.smooth hg.smooth⟩

theorem zeroRad : Radiates k (fun _ : Point n => 0) := by
  refine ⟨Eventually.of_forall fun _ => zeroReg,?_⟩
  unfold rad D
  simpa using (tendsto_const_nhds (x := (0:ℂ)) (f := infinityE n))

theorem Radiates.sum {α : Type*} {F : α → Point n → ℂ} (s : Finset α)
    (h : ∀ i ∈ s, Radiates k (F i)) : Radiates k (fun y => ∑ i ∈ s, F i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zeroRad (k := k) (n := n))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem avgRadiates (S : SphereData n) (φ : Density n) (b : Ball n) :
    Radiates k (avg S φ (surface R b)) := by
  have hfar : ∀ᶠ y in infinityE n, y ∈ outside b := farOutside b (x := id) goFar
  refine ⟨hfar.mono fun _ h => avgReg S φ R b h,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hp : 0 < ‖φ‖+1 := by positivity
  let L := comap (fun p : Point n × Sph n => euclidean p.1) atTop
  have ht := freeEmits R b (l := L) (x := Prod.fst) Prod.snd tendsto_comap
  have hu : ∀ᶠ y in infinityE n, ∀ u : Sph n, dist (rad k (free R b u.val) y) 0 < ε/(‖φ‖+1) :=
    farUniform (Metric.tendsto_nhds.mp ht _ (div_pos hε hp))
  filter_upwards [hfar,hu] with y hy h
  rw [dist_zero_right,(surfaceFamily R b).avgRad S φ (openOutside b) hy]
  apply lt_of_le_of_lt (b := ‖φ‖ * (ε/(‖φ‖+1)))
  · apply probNorm
    intro u
    rw [norm_mul]
    apply mul_le_mul (φ.norm_coe_le_norm u) _ (norm_nonneg _) (norm_nonneg _)
    simpa [surface] using (h u).le
  · exact (mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hp)).trans_eq
      (mul_div_cancel₀ _ hp.ne')

end Layer
end Physical
end Passive
end
