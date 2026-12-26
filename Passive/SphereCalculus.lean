import Passive.SphereMeasure

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}

namespace Spherical
open scoped Pointwise RealInnerProductSpace

attribute [local instance] compact

theorem cint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Sph n → V}
    (hf : Continuous f) {μ : Measure (Sph n)} [IsFiniteMeasure μ] : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Differentiate only at the slice of interest. A compact tube provides domination. -/
theorem hasDeriv_sphere {μ : Measure (Sph n)} [IsFiniteMeasure μ] {x : ℝ}
    (F : ℝ × Point n → ℝ) (g : Sph n → ℝ)
    (hf : ∀ u : Sph n, ContDiffAt ℝ 1 F (x, u.val))
    (hd : ∀ u : Sph n, HasDerivAt (fun t => F (t, u.val)) (g u) x) :
    HasDerivAt (fun t => ∫ u : Sph n, F (t,u.val) ∂μ) (∫ u, g u ∂μ) x := by
  let pair : ℝ × Sph n → ℝ × Point n := fun p => (p.1,p.2.val)
  have cp : Continuous pair := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let good := {p | ContDiffAt ℝ 1 F p}
  have go : IsOpen good := isOpen_iff_mem_nhds.mpr fun _ h =>
    (show ContDiffAt ℝ 1 F _ from h).eventually (by simp)
  have gs : ({x} : Set ℝ) ×ˢ (univ : Set (Sph n)) ⊆ pair ⁻¹' good := by
    rintro ⟨y,u⟩ ⟨h, -⟩
    change y = x at h
    subst y
    exact hf u
  obtain ⟨a,b,ao,_,xa,ub,ab⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (go.preimage cp) gs
  have ax := xa (mem_singleton x)
  obtain ⟨δ,hδ,ha⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ao.mem_nhds ax)
  let S := closedBall x δ
  have hs : S ∈ 𝓝 x := closedBall_mem_nhds x hδ
  have fg (y : ℝ) (hy : y ∈ S) (u : Sph n) : ContDiffAt ℝ 1 F (y,u.val) :=
    ab (show (y,u) ∈ a ×ˢ b from ⟨ha hy,ub (mem_univ _)⟩)
  let D : ℝ → Sph n → ℝ := fun t u => fderiv ℝ F (t,u.val) (1,0)
  have dg (y : ℝ) (hy : y ∈ S) (u : Sph n) :
      HasDerivAt (fun t => F (t,u.val)) (D y u) y :=
    ((fg y hy u).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_id' y).prodMk (hasDerivAt_const y u.val))
  have cf (y : ℝ) (hy : y ∈ S) : Continuous (fun u : Sph n => F (y,u.val)) := by
    rw [continuous_iff_continuousAt]
    intro u
    exact (fg y hy u).continuousAt.comp (f := fun w : Sph n => (y,w.val))
      (continuous_const.prodMk continuous_subtype_val).continuousAt
  have cd : ContinuousOn (fun p : ℝ × Sph n => D p.1 p.2) (S ×ˢ univ) := by
    rintro ⟨y,u⟩ ⟨hy,-⟩
    have h := (fg y hy u).continuousAt_fderiv (by simp)
    exact ((h.comp (f := pair) cp.continuousAt).clm_apply
      (continuousAt_const (y := ((1,0) : ℝ × Point n)))).continuousWithinAt
  have cx : Continuous (D x) := by
    apply continuousOn_univ.mp
    exact cd.comp (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun u : Sph n => (x,u)) univ (S ×ˢ univ) from
        fun _ _ => ⟨mem_of_mem_nhds hs,mem_univ _⟩)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x δ).prod isCompact_univ).exists_bound_of_continuousOn cd
  have eq : g = D x := funext fun u => (hd u).unique (dg _ (mem_of_mem_nhds hs) _)
  rw [eq]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y (u : Sph n) => F (y,u.val)) (F' := D) (bound := fun _ => C) hs
    (by filter_upwards [hs] with t ht using (cf t ht).aestronglyMeasurable)
    (cint (cf x (mem_of_mem_nhds hs))) cx.aestronglyMeasurable
    (ae_of_all _ fun u t ht => hC (t,u) ⟨ht,mem_univ _⟩) (integrable_const C)
    (ae_of_all _ fun u t ht => dg t ht u)).2

theorem dot_bound (v u : Sph n) : |dot v.val u.val| ≤ 1 := by
  have h := norm_inner_le_norm (𝕜 := ℝ) (embed v.val) (embed u.val)
  rwa [inner_embed, Real.norm_eq_abs, norm_embed, norm_embed, sph_unit, sph_unit,
    one_mul] at h

def rad (t z : ℝ) : ℝ := 1 - 2*t*z + t^2

def weight (n : ℕ) (q : ℝ) : ℝ := ((Real.sqrt q)^n)⁻¹

theorem rad_pos {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (v u : Sph n) :
    0 < rad t (dot v.val u.val) := by
  have hz := abs_le.mp (dot_bound v u)
  unfold rad
  rcases le_total 0 t with h|h
  · nlinarith [sq_pos_of_pos (sub_pos.mpr ht.2)]
  · nlinarith [sq_pos_of_pos (sub_pos.mpr ht.1)]

theorem weight_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 1 f x) (hp : 0 < f x) :
    ContDiffAt ℝ 1 (fun y => weight n (f y)) x :=
  ((hf.sqrt hp.ne').pow _).inv (pow_ne_zero _ (Real.sqrt_pos.mpr hp).ne')

theorem weight_deriv (hn : 2 ≤ n) {f : ℝ → ℝ} {x f' : ℝ} (hf : HasDerivAt f f' x)
    (hp : 0 < f x) :
    HasDerivAt (fun y => weight n (f y)) (-(n : ℝ)*f' * weight n (f x)/(2*f x)) x := by
  have h := ((hf.sqrt hp.ne').pow n).inv (pow_ne_zero _ (Real.sqrt_pos.mpr hp).ne')
  convert! h using 1
  unfold weight
  have r : 0 < Real.sqrt (f x) := Real.sqrt_pos.mpr hp
  have hr : (Real.sqrt (f x)) ^ (n-1) = (Real.sqrt (f x))^n / Real.sqrt (f x) := by
    rw [eq_div_iff r.ne', ← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)]
  simp only [Pi.pow_apply,hr]
  field_simp
  rw [Real.sq_sqrt hp.le]

theorem dot_add (x y u : Point n) : dot (x+y) u = dot x u + dot y u := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot_sub (x y u : Point n) : dot (x-y) u = dot x u - dot y u := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dot_reflect (x : Point n) (u : Sph n) (v : Point n) :
    dot v (reflect x u).val = 2 * (dot x u.val / dot x x) * dot v x - dot v u.val := by
  unfold dot
  simp_rw [reflect_coord, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold dot
  ring

theorem coord_cont (i : Fin n) : Continuous (fun u : Sph n => u.val i) :=
  (continuous_apply i).comp continuous_subtype_val

theorem dot_cont (v : Point n) : Continuous (fun u : Sph n => dot v u.val) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (coord_cont i))

theorem wt_cont {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (v : Sph n) :
    Continuous (fun u : Sph n => weight n (rad t (dot v.val u.val))) := by
  apply Continuous.inv₀
  · apply Continuous.pow
    apply Continuous.sqrt
    exact (continuous_const.sub (continuous_const.mul (dot_cont v.val))).add continuous_const
  · intro u
    exact pow_ne_zero _ (Real.sqrt_pos.mpr (rad_pos ht _ _)).ne'

end Spherical
end Physical
end Passive
end
