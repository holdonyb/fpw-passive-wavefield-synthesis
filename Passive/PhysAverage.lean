import Passive.PhysPole

/-! Smooth parameter integration and the exterior equation for a combined layer. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

abbrev Density (n : ℕ) := C(Sph n,ℂ)

section Average
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set (Point n)} {x : Point n}
variable {F : Point n × Point n → E}

def Family (F : Point n × Point n → E) (U : Set (Point n)) : Prop :=
  ∀ x ∈ U, ∀ u : Sph n, ContDiffAt ℝ ∞ F (x,u.val)

def dx (F : Point n × Point n → E) (p : Point n × Point n) : Point n →L[ℝ] E :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ _ _)

theorem Family.next (h : Family F U) : Family (Layer.dx F) U :=
  fun x hx u => ((h x hx u).fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

theorem Family.differential (h : Family F U) (hx : x ∈ U) (u : Sph n) :
    HasFDerivAt (fun x => F (x,u.val)) (dx F (x,u.val)) x :=
  ((h _ hx u).differentiableAt (by simp)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_left x u.val)

theorem Family.cont (h : Family F U) (hx : x ∈ U) :
    Continuous (fun u : Sph n => F (x,u.val)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  exact (h x hx u).continuousAt.comp (f := fun v : Sph n => (x,v.val))
    (continuous_const.prodMk continuous_subtype_val).continuousAt

variable [NormedSpace ℂ E]
variable (S : SphereData n) (φ : Density n)

def avg (F : Point n × Point n → E) (x : Point n) : E :=
  ∫ u : Sph n, φ u • F (x,u.val) ∂S.μ

theorem cInt {E : Type} [NormedAddCommGroup E] {f : Sph n → E} (hc : Continuous f) :
    Integrable f S.μ := by
  letI := S.prob
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem Family.bound (h : Family F U) (ho : IsOpen U) (hx : x ∈ U) :
    ∃ s ∈ 𝓝 x, s ⊆ U ∧ ∃ C : ℝ, ∀ y ∈ s, ∀ u : Sph n, ‖φ u • F (y,u.val)‖ ≤ C := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let g (p : Point n × Sph n) := ‖φ p.2 • F (p.1,p.2.val)‖
  have hc : ContinuousOn g (closedBall x r ×ˢ (univ : Set (Sph n))) := by
    rintro ⟨y,u⟩ hy
    have hf : ContinuousAt (fun p : Point n × Sph n => F (p.1,p.2.val)) (y,u) :=
      (h y (hs hy.1) u).continuousAt.comp (f := fun p : Point n × Sph n => (p.1,p.2.val))
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
    exact (((φ.continuous.comp continuous_snd).continuousAt.smul hf).norm).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x r).prod isCompact_univ).bddAbove_image hc
  exact ⟨_,closedBall_mem_nhds x hr,hs,C,fun y hy u =>
    hC ⟨(y,u),⟨hy,mem_univ _⟩,rfl⟩⟩

variable [SMulCommClass ℝ ℂ E]

theorem Family.avgHas (h : Family F U) (ho : IsOpen U) (hx : x ∈ U) :
    HasFDerivAt (avg S φ F) (avg S φ (dx F) x) x := by
  letI := S.prob
  obtain ⟨s,hs,hsub,C,hC⟩ := h.next.bound φ ho hx
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y (u : Sph n) => φ u • F (y,u.val))
    (F' := fun y (u : Sph n) => φ u • dx F (y,u.val))
    (bound := fun _ => C) hs ?_ ?_ ?_ ?_ (integrable_const C) ?_
  · filter_upwards [ho.mem_nhds hx] with y hy
    exact (φ.continuous.smul (h.cont hy)).aestronglyMeasurable
  · exact cInt S (φ.continuous.smul (h.cont hx))
  · exact (φ.continuous.smul (h.next.cont hx)).aestronglyMeasurable
  · exact Eventually.of_forall fun u y hy => hC y hy u
  · exact Eventually.of_forall fun u y hy => (h.differential (hsub hy) u).const_smul _

theorem Family.avgSmooth (h : Family F U) (ho : IsOpen U) :
    ContDiffOn ℝ ∞ (avg S φ F) U := by
  apply contDiffOn_infty.mpr
  intro m
  induction m generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx => (h.avgHas S φ ho hx).continuousAt.continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    exact ⟨fun x hx => (h.avgHas S φ ho hx).differentiableAt.differentiableWithinAt,
      fun he => (WithTop.natCast_ne_top m he).elim,
      (ih h.next).congr (fun x hx => (h.avgHas S φ ho hx).fderiv)⟩

end Average

variable {U : Set (Point n)} {x : Point n} {F : Point n × Point n → ℂ}
variable (S : SphereData n) (φ : Density n)

def dX (v : Point n) (F : Point n × Point n → ℂ) (p : Point n × Point n) := dx F p v

theorem Family.dir (h : Family F U) (v : Point n) : Family (dX v F) U :=
  fun x hx u => (h.next x hx u).clm_apply contDiffAt_const

theorem Family.dir_eq (h : Family F U) (hx : x ∈ U) (u : Sph n) (v : Point n) :
    D v (fun y => F (y,u.val)) x = dX v F (x,u.val) := by
  rw [D,(h.differential hx u).fderiv,dX]

theorem Family.dir2_eq (h : Family F U) (ho : IsOpen U) (hx : x ∈ U) (u : Sph n)
    (v : Point n) : D v (D v (fun y => F (y,u.val))) x = dX v (dX v F) (x,u.val) := by
  have he : D v (fun y => F (y,u.val)) =ᶠ[𝓝 x] fun y => dX v F (y,u.val) :=
    (ho.eventually_mem hx).mono fun _ hy => h.dir_eq hy u v
  exact ((dcongr he v).eq_of_nhds).trans ((h.dir v).dir_eq hx u v)

theorem Family.avgD (h : Family F U) (ho : IsOpen U) (hx : x ∈ U) (v : Point n) :
    D v (avg S φ F) x = avg S φ (dX v F) x := by
  rw [D,(h.avgHas S φ ho hx).fderiv]
  unfold avg
  rw [ContinuousLinearMap.integral_apply (cInt S (φ.continuous.smul (h.next.cont hx)))]
  rfl

theorem Family.avgD2 (h : Family F U) (ho : IsOpen U) (hx : x ∈ U) (v : Point n) :
    D v (D v (avg S φ F)) x = avg S φ (dX v (dX v F)) x := by
  have he : D v (avg S φ F) =ᶠ[𝓝 x] avg S φ (dX v F) :=
    (ho.eventually_mem hx).mono fun _ hy => h.avgD S φ ho hy v
  rw [(dcongr he v).eq_of_nhds,(h.dir v).avgD S φ ho hx]

theorem Family.reg (h : Family F U) (ho : IsOpen U) (hx : x ∈ U)
    (he : ∀ u : Sph n, Regular k (fun y => F (y,u.val)) x) :
    Regular k (avg S φ F) x := by
  refine ⟨(h.avgSmooth S φ ho).contDiffAt (ho.mem_nhds hx),?_⟩
  let e : Fin n → Point n := Runge.unitAxis
  let g (i : Fin n) (u : Sph n) := φ u * dX (e i) (dX (e i) F) (x,u.val)
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (g i) S.μ :=
    cInt S (φ.continuous.mul (((h.dir _).dir _).cont hx))
  have hL : laplacian (avg S φ F) x = ∫ u, ∑ i, g i u ∂S.μ := by
    rw [integral_finsetSum _ hi]
    exact Finset.sum_congr rfl fun i _ => h.avgD2 S φ ho hx (e i)
  have hh (u : Sph n) : ∑ i, g i u = -((k:ℂ)^2) * (φ u * F (x,u.val)) := by
    have hq : laplacian (fun y => F (y,u.val)) x = -((k:ℂ)^2) * F (x,u.val) := by
      rw [neg_mul]
      exact eq_neg_of_add_eq_zero_left (he u).pde
    unfold g
    rw [← Finset.mul_sum]
    have hj : ∑ i, dX (e i) (dX (e i) F) (x,u.val) = laplacian (fun y => F (y,u.val)) x :=
      Finset.sum_congr rfl fun i _ => (h.dir2_eq ho hx u (e i)).symm
    rw [hj,hq,mul_left_comm]
  rw [HelmholtzOperator,hL]
  simp only [hh,avg,smul_eq_mul]
  rw [integral_const_mul,neg_mul,neg_add_cancel]

def surface (R : Radial n k) (b : Ball n) :=
  fun p : Point n × Point n => free R b p.2 p.1

theorem surfaceFamily (R : Radial n k) (b : Ball n) : Family (surface R b) (outside b) :=
  fun _ hx u => freeSmooth R hx u

theorem avgReg (R : Radial n k) (b : Ball n) (h : x ∈ outside b) :
    Regular k (avg S φ (surface R b)) x :=
  (surfaceFamily R b).reg S φ (openOutside b) h (freeReg R h)

theorem probNorm {g : Sph n → ℂ} {C : ℝ} (h : ∀ u, ‖g u‖ ≤ C) :
    ‖∫ u, g u ∂S.μ‖ ≤ C := by
  letI := S.prob
  simpa only [probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ := S.μ) (Eventually.of_forall h))

theorem avgBound {C : ℝ} (h : ∀ u : Sph n, ‖F (x,u.val)‖ ≤ C) :
    ‖avg S φ F x‖ ≤ C * ‖φ‖ := by
  apply probNorm
  intro u
  rw [smul_eq_mul,norm_mul,mul_comm]
  exact mul_le_mul (h u) (φ.norm_coe_le_norm u) (norm_nonneg _) ((norm_nonneg _).trans (h u))

theorem Family.avgSub (h : Family F U) (hx : x ∈ U) (ψ : Density n) :
    avg S φ F x - avg S ψ F x = avg S (φ-ψ) F x := by
  unfold avg
  rw [← integral_sub (cInt S (φ.continuous.smul (h.cont hx)))
    (cInt S (ψ.continuous.smul (h.cont hx)))]
  simp only [ContinuousMap.sub_apply,sub_smul]

def rad (k : ℝ) (f : Point n → ℂ) (x : Point n) : ℂ :=
  outgoingScale n k (euclidean x) * (D (ray x) f x - I * k * f x)

theorem Family.avgRad (h : Family F U) (ho : IsOpen U) (hx : x ∈ U) :
    rad k (avg S φ F) x = ∫ u : Sph n, φ u * rad k (fun y => F (y,u.val)) x ∂S.μ := by
  unfold rad
  rw [h.avgD S φ ho hx]
  unfold avg
  rw [← integral_const_mul, ← integral_sub (cInt S (φ.continuous.smul ((h.dir _).cont hx)))
    ((cInt S (φ.continuous.smul (h.cont hx))).const_mul _),← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [h.dir_eq hx u,smul_eq_mul]
  ring

end Layer
end Physical
end Passive
end
