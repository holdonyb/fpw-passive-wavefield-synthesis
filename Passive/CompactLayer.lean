import Passive.PhysRadiation

/-! Integration over compact source sets. The Sommerfeld estimate is uniform in the source point. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Cavity
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

variable {J : Set (Point n)}
section Average
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set (Point n)} {x : Point n}
variable {F : Point n × Point n → E}

def CompactFamily (J : Set (Point n)) (F : Point n × Point n → E) (U : Set (Point n)) : Prop :=
  ∀ x ∈ U, ∀ u : J, ContDiffAt ℝ ∞ F (x,u.val)

theorem CompactFamily.next (h : CompactFamily J F U) : CompactFamily J (Layer.dx F) U :=
  fun x hx u => ((h x hx u).fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

theorem CompactFamily.differential (h : CompactFamily J F U) (hx : x ∈ U) (u : J) :
    HasFDerivAt (fun x => F (x,u.val)) (dx F (x,u.val)) x :=
  ((h _ hx u).differentiableAt (by simp)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_left x u.val)

theorem CompactFamily.cont (h : CompactFamily J F U) (hx : x ∈ U) :
    Continuous (fun u : J => F (x,u.val)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  exact (h x hx u).continuousAt.comp (f := fun v : J => (x,v.val))
    (continuous_const.prodMk continuous_subtype_val).continuousAt

variable [CompactSpace J]
variable [NormedSpace ℂ E]
variable (μ : Measure J) [IsFiniteMeasure μ] (φ : C(J,ℂ))

def layerIntegral (F : Point n × Point n → E) (x : Point n) : E :=
  ∫ u : J, φ u • F (x,u.val) ∂μ

theorem integrable_continuous {E : Type} [NormedAddCommGroup E] {f : J → E} (hc : Continuous f) :
    Integrable f μ := by
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem CompactFamily.bound (h : CompactFamily J F U) (ho : IsOpen U) (hx : x ∈ U) :
    ∃ s ∈ 𝓝 x, s ⊆ U ∧ ∃ C : ℝ, ∀ y ∈ s, ∀ u : J, ‖φ u • F (y,u.val)‖ ≤ C := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let g (p : Point n × J) := ‖φ p.2 • F (p.1,p.2.val)‖
  have hc : ContinuousOn g (closedBall x r ×ˢ (univ : Set (J))) := by
    rintro ⟨y,u⟩ hy
    have hf : ContinuousAt (fun p : Point n × J => F (p.1,p.2.val)) (y,u) :=
      (h y (hs hy.1) u).continuousAt.comp (f := fun p : Point n × J => (p.1,p.2.val))
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
    exact (((φ.continuous.comp continuous_snd).continuousAt.smul hf).norm).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x r).prod isCompact_univ).bddAbove_image hc
  exact ⟨_,closedBall_mem_nhds x hr,hs,C,fun y hy u =>
    hC ⟨(y,u),⟨hy,mem_univ _⟩,rfl⟩⟩

variable [SMulCommClass ℝ ℂ E]

theorem CompactFamily.layerIntegralHas (h : CompactFamily J F U) (ho : IsOpen U) (hx : x ∈ U) :
    HasFDerivAt (layerIntegral μ φ F) (layerIntegral μ φ (dx F) x) x := by
  obtain ⟨s,hs,hsub,C,hC⟩ := h.next.bound φ ho hx
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y (u : J) => φ u • F (y,u.val))
    (F' := fun y (u : J) => φ u • dx F (y,u.val))
    (bound := fun _ => C) hs ?_ ?_ ?_ ?_ (integrable_const C) ?_
  · filter_upwards [ho.mem_nhds hx] with y hy
    exact (φ.continuous.smul (h.cont hy)).aestronglyMeasurable
  · exact integrable_continuous μ (φ.continuous.smul (h.cont hx))
  · exact (φ.continuous.smul (h.next.cont hx)).aestronglyMeasurable
  · exact Eventually.of_forall fun u y hy => hC y hy u
  · exact Eventually.of_forall fun u y hy => (h.differential (hsub hy) u).const_smul _

theorem CompactFamily.layerIntegralSmooth (h : CompactFamily J F U) (ho : IsOpen U) :
    ContDiffOn ℝ ∞ (layerIntegral μ φ F) U := by
  apply contDiffOn_infty.mpr
  intro m
  induction m generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx => (h.layerIntegralHas μ φ ho hx).continuousAt.continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    exact ⟨fun x hx => (h.layerIntegralHas μ φ ho hx).differentiableAt.differentiableWithinAt,
      fun he => (WithTop.natCast_ne_top m he).elim,
      (ih h.next).congr (fun x hx => (h.layerIntegralHas μ φ ho hx).fderiv)⟩

end Average

variable {U : Set (Point n)} {x : Point n} {F : Point n × Point n → ℂ}
variable (μ : Measure J) [IsFiniteMeasure μ] (φ : C(J,ℂ))

theorem CompactFamily.dir (h : CompactFamily J F U) (v : Point n) : CompactFamily J (dX v F) U :=
  fun x hx u => (h.next x hx u).clm_apply contDiffAt_const

theorem CompactFamily.dir_eq (h : CompactFamily J F U) (hx : x ∈ U) (u : J) (v : Point n) :
    D v (fun y => F (y,u.val)) x = dX v F (x,u.val) := by
  rw [D,(h.differential hx u).fderiv,dX]

theorem CompactFamily.dir2_eq (h : CompactFamily J F U) (ho : IsOpen U) (hx : x ∈ U) (u : J)
    (v : Point n) : D v (D v (fun y => F (y,u.val))) x = dX v (dX v F) (x,u.val) := by
  have he : D v (fun y => F (y,u.val)) =ᶠ[𝓝 x] fun y => dX v F (y,u.val) :=
    (ho.eventually_mem hx).mono fun _ hy => h.dir_eq hy u v
  exact ((dcongr he v).eq_of_nhds).trans ((h.dir v).dir_eq hx u v)

variable [CompactSpace J]

theorem CompactFamily.layerIntegralD (h : CompactFamily J F U) (ho : IsOpen U) (hx : x ∈ U) (v : Point n) :
    D v (layerIntegral μ φ F) x = layerIntegral μ φ (dX v F) x := by
  rw [D,(h.layerIntegralHas μ φ ho hx).fderiv]
  unfold layerIntegral
  rw [ContinuousLinearMap.integral_apply (integrable_continuous μ (φ.continuous.smul (h.next.cont hx)))]
  rfl

theorem CompactFamily.layerIntegralD2 (h : CompactFamily J F U) (ho : IsOpen U) (hx : x ∈ U) (v : Point n) :
    D v (D v (layerIntegral μ φ F)) x = layerIntegral μ φ (dX v (dX v F)) x := by
  have he : D v (layerIntegral μ φ F) =ᶠ[𝓝 x] layerIntegral μ φ (dX v F) :=
    (ho.eventually_mem hx).mono fun _ hy => h.layerIntegralD μ φ ho hy v
  rw [(dcongr he v).eq_of_nhds,(h.dir v).layerIntegralD μ φ ho hx]

theorem CompactFamily.reg (h : CompactFamily J F U) (ho : IsOpen U) (hx : x ∈ U)
    (he : ∀ u : J, Regular k (fun y => F (y,u.val)) x) :
    Regular k (layerIntegral μ φ F) x := by
  refine ⟨(h.layerIntegralSmooth μ φ ho).contDiffAt (ho.mem_nhds hx),?_⟩
  let e : Fin n → Point n := Runge.unitAxis
  let g (i : Fin n) (u : J) := φ u * dX (e i) (dX (e i) F) (x,u.val)
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (g i) μ :=
    integrable_continuous μ (φ.continuous.mul (((h.dir _).dir _).cont hx))
  have hL : laplacian (layerIntegral μ φ F) x = ∫ u, ∑ i, g i u ∂μ := by
    rw [integral_finsetSum _ hi]
    exact Finset.sum_congr rfl fun i _ => h.layerIntegralD2 μ φ ho hx (e i)
  have hh (u : J) : ∑ i, g i u = -((k:ℂ)^2) * (φ u * F (x,u.val)) := by
    have hq : laplacian (fun y => F (y,u.val)) x = -((k:ℂ)^2) * F (x,u.val) := by
      rw [neg_mul]
      exact eq_neg_of_add_eq_zero_left (he u).pde
    unfold g
    rw [← Finset.mul_sum]
    have hj : ∑ i, dX (e i) (dX (e i) F) (x,u.val) = laplacian (fun y => F (y,u.val)) x :=
      Finset.sum_congr rfl fun i _ => (h.dir2_eq ho hx u (e i)).symm
    rw [hj,hq,mul_left_comm]
  rw [HelmholtzOperator,hL]
  simp only [hh,layerIntegral,smul_eq_mul]
  rw [integral_const_mul,neg_mul,neg_add_cancel]

theorem CompactFamily.layerIntegralRad (h : CompactFamily J F U) (ho : IsOpen U) (hx : x ∈ U) :
    rad k (layerIntegral μ φ F) x = ∫ u : J, φ u * rad k (fun y => F (y,u.val)) x ∂μ := by
  unfold rad
  rw [h.layerIntegralD μ φ ho hx]
  unfold layerIntegral
  rw [← integral_const_mul, ← integral_sub (integrable_continuous μ (φ.continuous.smul ((h.dir _).cont hx)))
    ((integrable_continuous μ (φ.continuous.smul (h.cont hx))).const_mul _),← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [h.dir_eq hx u,smul_eq_mul]
  ring

theorem CompactFamily.radiates (h : CompactFamily J F U) (ho : IsOpen U)
    (hf : ∀ᶠ x in infinityE n, x ∈ U)
    (hr : ∀ x ∈ U, ∀ u : J, Regular k (fun y => F (y,u.val)) x)
    (ht : Emits k (Prod.fst : Point n × J → Point n)
      (fun p y => F (y,p.2.val)) (comap (fun p : Point n × J => euclidean p.1) atTop)) :
    Radiates k (layerIntegral μ φ F) := by
  refine ⟨hf.mono fun x hx => h.reg μ φ ho hx (hr x hx),Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let M := ‖φ‖ * μ.real univ
  have hp : 0 < M + 1 := by unfold M; positivity
  let t := ε/(M+1)
  have ht' : 0 < t := div_pos hε hp
  have hu : ∀ᶠ x in infinityE n, ∀ u : J, dist (rad k (fun y => F (y,u.val)) x) 0 < t :=
    farUniform (Metric.tendsto_nhds.mp ht _ ht')
  filter_upwards [hf,hu] with x hx hs
  rw [dist_zero_right,h.layerIntegralRad μ φ ho hx]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C := ‖φ‖*t) ?_) ?_
  · apply Eventually.of_forall
    intro u
    rw [norm_mul]
    exact mul_le_mul (φ.norm_coe_le_norm u) (by simpa using (hs u).le)
      (norm_nonneg _) (norm_nonneg _)
  · rw [mul_right_comm]
    exact (mul_lt_mul_of_pos_right (lt_add_one M) ht').trans_eq (mul_div_cancel₀ _ hp.ne')
end Cavity
end Passive
end
