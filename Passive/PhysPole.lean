import Passive.PhysRegular

/-! Radial Helmholtz solutions, dipoles and a combined layer on one sphere. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

variable (R : Radial n k) {x z : Point n}

def pole (z x : Point n) : ℂ := R.f (euclidean (x-z))

def slope (r : ℝ) : ℂ := deriv R.f r / r

theorem fsmooth {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ ∞ R.f r :=
  R.smooth.contDiffAt (Ioi_mem_nhds hr)

theorem dfsmooth {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ ∞ (deriv R.f) r :=
  ((fsmooth R hr).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem pole_smooth (h : 0 < euclidean (x-z)) : ContDiffAt ℝ ∞ (pole R z) x :=
  (fsmooth R h).comp (f := fun y => euclidean (y-z)) x ((eSmooth h).comp (f := fun y => y-z) x (contDiffAt_id.sub contDiffAt_const))

theorem Drad {g : ℝ → ℂ} (h : 0 < euclidean (x-z))
    (hd : DifferentiableAt ℝ g (euclidean (x-z))) (v : Point n) :
    D v (fun y => g (euclidean (y-z))) x =
      (dot (ray (x-z)) v : ℂ) * deriv g (euclidean (x-z)) := by
  change fderiv ℝ (g ∘ fun y => euclidean (y-z)) x v = _
  rw [fderiv_comp x hd (radiusDeriv z h).differentiableAt, (radiusDeriv z h).fderiv,
    ← toSpanSingleton_deriv, ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
    eform_apply,Complex.real_smul]

theorem pole_d (h : 0 < euclidean (x-z)) (v : Point n) :
    D v (pole R z) x = (dot (ray (x-z)) v : ℂ) * deriv R.f (euclidean (x-z)) :=
  Drad h ((fsmooth R h).differentiableAt (by simp)) v

theorem slope_has {r : ℝ} (hr : 0 < r) : HasDerivAt (slope R)
    ((deriv (deriv R.f) r * r - deriv R.f r) / (r:ℂ)^2) r := by
  have hd := ((dfsmooth R hr).differentiableAt (by simp)).hasDerivAt
  have he : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 r := by
    simpa using! (Complex.ofRealCLM.hasFDerivAt (x := r)).hasDerivAt
  simpa [slope] using! hd.div he (Complex.ofReal_ne_zero.mpr hr.ne')

theorem dlin (x z u : Point n) : HasFDerivAt
    (fun y => (dot (y-z) u : ℂ)) (Complex.ofRealCLM.comp (eform u)) x := by
  have e : (fun y => (dot (y-z) u : ℂ)) = Complex.ofRealCLM ∘
      (fun y => dot u y - dot u z) := by
    ext y : 1
    rw [Runge.dot_comm,dotDiff]
    rfl
  rw [e]
  exact Complex.ofRealCLM.hasFDerivAt.comp x ((hasFDerivAt_dot u x).sub_const _)

theorem eNear (h : 0 < euclidean (x-z)) : ∀ᶠ y in 𝓝 x, 0 < euclidean (y-z) :=
  (econt.comp (continuous_id.sub continuous_const)).continuousAt.eventually (lt_mem_nhds h)

theorem pole_dd (h : 0 < euclidean (x-z)) (u v : Point n) :
    D v (D u (pole R z)) x =
      (dot (ray (x-z)) v : ℂ) * dot (ray (x-z)) u *
        (deriv (deriv R.f) (euclidean (x-z)) - slope R (euclidean (x-z))) +
      (dot u v : ℂ) * slope R (euclidean (x-z)) := by
  have he : D u (pole R z) =ᶠ[𝓝 x] fun y => (dot (y-z) u : ℂ) * slope R (euclidean (y-z)) := by
    filter_upwards [eNear h] with y hy
    rw [pole_d R hy,rayEval,slope,Complex.ofReal_div]
    ring
  have hd := slope_has R h
  have hr : DifferentiableAt ℝ (fun y => slope R (euclidean (y-z))) x :=
    hd.differentiableAt.comp (f := fun y => euclidean (y-z)) x (radiusDeriv z h).differentiableAt
  have da := Drad h hd.differentiableAt v
  rw [hd.deriv] at da
  rw [(dcongr he v).eq_of_nhds,D,fderiv_fun_mul (dlin x z u).differentiableAt hr,add_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,(dlin x z u).fderiv,
    ContinuousLinearMap.comp_apply,eform_apply,Complex.ofRealCLM_apply]
  unfold D at da
  rw [da,rayEval,rayEval,Complex.ofReal_div,Complex.ofReal_div,slope]
  have h0 := Complex.ofReal_ne_zero.mpr h.ne'
  field_simp

theorem pole_regular (h : 0 < euclidean (x-z)) : Regular k (pole R z) x := by
  refine ⟨pole_smooth R h,?_⟩
  have hd (i : Fin n) : secondDirectionalDerivative i (pole R z) x =
      (ray (x-z) i : ℂ)^2 * (deriv (deriv R.f) (euclidean (x-z)) - slope R (euclidean (x-z))) +
      slope R (euclidean (x-z)) := by
    have hs := pole_dd R h (Runge.unitAxis i) (Runge.unitAxis i)
    rw [Runge.dot_comm _ (Runge.unitAxis i), Runge.dot_unitAxis,Runge.dot_unitAxis_self,
      Complex.ofReal_one,one_mul,← sq] at hs
    exact hs
  have hr : ∑ i, (ray (x-z) i : ℂ)^2 = 1 := by
    have he := rayDot h
    unfold dot at he
    simp only [← sq] at he
    exact_mod_cast he
  unfold HelmholtzOperator laplacian
  simp only [hd,Finset.sum_add_distrib,← Finset.sum_mul,hr,one_mul,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  convert R.ode _ h using 1
  unfold pole slope
  ring

theorem dip_regular (h : 0 < euclidean (x-z)) (v : Point n) :
    Regular k (D v (pole R z)) x :=
  Regular.d ((eNear h).mono fun _ hy => pole_regular R hy) v

def rim (b : Ball n) (u : Point n) : Point n := b.center + b.radius • u

def outside (b : Ball n) := {x : Point n | b.radius < euclidean (x-b.center)}

theorem openOutside (b : Ball n) : IsOpen (outside b) :=
  isOpen_lt continuous_const (econt.comp (continuous_id.sub continuous_const))

theorem onrim (b : Ball n) (u : Sph n) : euclidean (rim b u.val - b.center) = b.radius := by
  rw [rim,add_sub_cancel_left,escale,abs_of_pos b.radius_pos,ue,mul_one]

theorem rimLower (b : Ball n) (u : Sph n) (x : Point n) :
    euclidean (x-b.center) - b.radius ≤ euclidean (x-rim b u.val) := by
  have h := etris x (rim b u.val) b.center
  rw [onrim] at h
  linarith

theorem rimAway {b : Ball n} (h : x ∈ outside b) (u : Sph n) :
    0 < euclidean (x-rim b u.val) :=
  (sub_pos.mpr h).trans_le (rimLower _ u x)

def dipWt (n : ℕ) (a : ℝ) : ℂ := -2 * (a:ℂ)^(n-1)
def monoWt (n : ℕ) (a : ℝ) : ℂ := ((n : ℂ)-2) * (a:ℂ)^(n-2)
def centWt (a : ℝ) : ℂ := if n=2 then (R.f a)⁻¹ else 0

/-- A double layer plus the monopole weight that cancels the diagonal remainder.
In dimension two a central pole restores the constant mode instead. -/
def free (b : Ball n) (u x : Point n) : ℂ :=
  dipWt n b.radius * D u (pole R (rim b u)) x +
  monoWt n b.radius * pole R (rim b u) x +
  centWt R b.radius * pole R b.center x

theorem freeReg {b : Ball n} (h : x ∈ outside b) (u : Sph n) :
    Regular k (free R b u.val) x :=
  (((dip_regular R (rimAway h u) _).mul _).add
    ((pole_regular R (rimAway h u)).mul _)).add
    ((pole_regular R (b.radius_pos.trans h)).mul _)

theorem smDot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Point n} {p : E} (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fun x => dot (f x) (g x)) p := by
  have hm : ContDiff ℝ ∞ (fun x : Point n × Point n => dot x.1 x.2) := by
    unfold dot
    fun_prop
  exact hm.contDiffAt.comp p (hf.prodMk hg)

theorem freeSmooth {b : Ball n} (h : x ∈ outside b) (u : Sph n) :
    ContDiffAt ℝ ∞ (fun t : Point n × Point n => free R b t.2 t.1) (x,u.val) := by
  let δ (t : Point n × Point n) := t.1 - rim b t.2
  have hd : ContDiff ℝ ∞ δ := by unfold δ rim; fun_prop
  have hp : 0 < euclidean (δ (x,u.val)) := rimAway h u
  have he := (eSmooth hp).comp (f := δ) (x,u.val) hd.contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun t : Point n × Point n =>
      D t.2 (pole R (rim b t.2)) t.1) (x,u.val) := by
    have hq : ContDiffAt ℝ ∞ (ray ∘ δ) (x,u.val) :=
      (he.inv hp.ne').smul hd.contDiffAt
    have hv := (smDot hq contDiffAt_snd)
    have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp (x,u.val) hv
    apply (hc.mul ((dfsmooth R hp).comp (x,u.val) he)).congr_of_eventuallyEq
    filter_upwards [he.continuousAt.eventually (lt_mem_nhds hp)] with t ht using
      pole_d R (x := t.1) (z := rim b t.2) ht t.2
  have hm := (fsmooth R hp).comp (x,u.val) he
  have ho := (pole_smooth R (x := x) (z := b.center) (b.radius_pos.trans h)).comp
    (f := Prod.fst) (x,u.val) contDiffAt_fst
  exact ((contDiffAt_const.mul hs).add (contDiffAt_const.mul hm)).add (contDiffAt_const.mul ho)

end Layer
end Physical
end Passive
end
