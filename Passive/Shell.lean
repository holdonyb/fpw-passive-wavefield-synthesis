import Passive.SphericalMeans

/-! A nonzero Wronskian obstructs even value approximation on a shell for sufficiently large clearance. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Closure
open Physical Physical.Layer
variable {n m : ℕ} {k : ℝ} {d : Point n} {K : Set (Point n)}

open scoped ComplexConjugate
variable (R : Radial n k)

lemma deriv_conj {r : ℝ} {f : ℝ → ℂ} {y : ℂ} (h : HasDerivAt f y r) :
    HasDerivAt (fun t => conj (f t)) (conj y) r :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r h

lemma twist_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => twist (deriv R.f t) (R.f t))
      (-(((n:ℂ)-1) / r) * twist (deriv R.f r) (R.f r)) r := by
  have h := ((fsmooth R hr).differentiableAt (by simp)).hasDerivAt
  have h' := ((dfsmooth R hr).differentiableAt (by simp)).hasDerivAt
  have h'' : deriv (deriv R.f) r =
      -(((n:ℂ)-1)/r) * deriv R.f r - (k:ℂ)^2 * R.f r := by
    linear_combination R.ode _ hr
  convert (h'.mul (deriv_conj h)).sub (h.mul (deriv_conj h')) using 1 <;> try rfl
  simp only [h'',twist,map_mul,map_sub,map_neg,map_div₀,map_pow,map_natCast,
    map_one,Complex.conj_ofReal]
  ring

def wronskian (r : ℝ) := (r:ℂ)^(n-1) * twist (deriv R.f r) (R.f r)

lemma wronskian_deriv (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (wronskian R) 0 r := by
  have he : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 r := by
    simpa using! (Complex.ofRealCLM.hasFDerivAt (x := r)).hasDerivAt
  have hp := he.fun_pow (n-1)
  convert hp.mul (twist_deriv R hr) using 1 <;> try rfl
  have h0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  have heq : (r:ℂ)^(n-1) = (r:ℂ)^(n-1-1) * r := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n-1)]
  rw [heq]
  field_simp
  ring

theorem wronskian_eq (hn : 2 ≤ n) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    wronskian R r = wronskian R s := by
  apply (convex_Ioi (𝕜 := ℝ) (0:ℝ)).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (f := wronskian R) _ _ hr hs
  · intro t ht
    exact (wronskian_deriv R hn ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [fderivWithin_of_isOpen isOpen_Ioi ht, (wronskian_deriv R hn ht).hasFDerivAt.fderiv]
    ext
    simp

theorem outgoing_twist (hn : 2 ≤ n) (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    twist (deriv R.f r) (R.f r) ≠ 0 := by
  intro hz
  have ha : ∀ s : ℝ, 0 < s → twist (deriv R.f s) (R.f s) = 0 := by
    intro s hs
    have he := wronskian_eq R hn hs hr
    rw [wronskian,wronskian,hz,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne'))
  have h := twist_limit R.farD R.far
  have hzero : Tendsto (fun s => twist (outgoingScale n k s * deriv R.f s)
      (outgoingScale n k s * R.f s)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    rw [scaled_twist,ha _ hs,mul_zero]
  have he := tendsto_nhds_unique h hzero
  have H : (2:ℂ) * I * k * R.c * conj R.c ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hk.ne')) R.c_ne) ((map_ne_zero _).mpr R.c_ne)
  apply H
  simp only [twist,map_mul,Complex.conj_I,Complex.conj_ofReal] at he
  linear_combination he

def shell (n : ℕ) (a b : ℝ) : Set (Point n) := {x | euclidean x ∈ Icc a b}

theorem shell_compact (n : ℕ) (a b : ℝ) : IsCompact (shell n a b) :=
  (regcompact n b).of_isClosed_subset (isClosed_Icc.preimage Physical.Layer.econt) (fun _ hx => hx.2)

theorem shell_member {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hd : dot d d = 1) :
    (shell n a b).Nonempty := by
  refine ⟨a • d,?_⟩
  change euclidean (a • d) ∈ Icc a b
  rw [escale,abs_of_pos ha,euclidean,hd,Real.sqrt_one,mul_one]
  exact ⟨le_rfl,hab⟩

theorem shell_not_packet (hn : 2 ≤ n) (hk : 0 < k)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hd : dot d d = 1) :
    ¬ ByPackets k (shell n a b) (⟨pole R 0⟩ : JetField n m) := by
  intro h
  have hh : ByPackets k (shell n a b) (⟨fun x => R.f (euclidean x)⟩ : JetField n m) := by
    have ep : pole R 0 = fun x => R.f (euclidean x) := by funext x; simp [pole]
    rwa [ep] at h
  have hS (r : ℝ) (hr : r ∈ Icc a b) :
      0 ≤ r ∧ ∀ u : Sph n, r • u.val ∈ shell n a b := by
    have hr' := ha.le.trans hr.1
    refine ⟨hr', fun u => ?_⟩
    change euclidean (r • u.val) ∈ Icc a b
    rwa [escale,abs_of_nonneg hr',ue,mul_one]
  obtain ⟨r,har,hrb⟩ := exists_between hab
  have hr := ha.trans har
  have he : (fun t => (0:ℂ)) =ᶠ[𝓝 r] (fun t => twist (R.f t) (R.f r)) := by
    filter_upwards [Icc_mem_nhds har hrb] with t ht
    exact (radial_means hn hd hS hh ht ⟨har.le,hrb.le⟩).symm
  have hf := ((fsmooth R hr).differentiableAt (by simp)).hasDerivAt
  have hw : HasDerivAt (fun t => twist (R.f t) (R.f r))
      (twist (deriv R.f r) (R.f r)) r :=
    (hf.mul_const (conj (R.f r))).sub ((deriv_conj hf).const_mul (R.f r))
  exact outgoing_twist R hn hk hr ((hw.congr_of_eventuallyEq he).unique (hasDerivAt_const _ _))

/-- An arbitrarily thick or thin shell with positive inner radius has a smooth
local Helmholtz target separated uniformly from all total fields at large
clearance. One value gap works for every incident direction and jet order. -/
theorem shell_obstruction (hn : 2 ≤ n) (hk : 0 < k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let K := shell n a b
    K.Nonempty ∧ IsCompact K ∧ ¬ IsConnected Kᶜ ∧
    ∃ (f : Point n → ℂ) (Ω : Set (Point n)) (B ε : ℝ),
      IsOpen Ω ∧ K ⊆ Ω ∧ ContDiffOn ℝ ∞ f Ω ∧ HelmholtzEquation k f Ω ∧
      0 < B ∧ 0 < ε ∧ ∀ (c : ℝ), B ≤ c → ∀ (d : Point n) (m : ℕ),
        ¬ Nonempty (SynthesisWitness n m k d K ⟨f⟩ ε c) := by
  obtain ⟨R⟩ := exists_radial hn hk
  let e := Interior.axis hn
  have hK := shell_compact n a b
  have hne := shell_member ha hab.le e.property
  have h := shell_not_packet (m := 0) R hn hk ha hab e.property
  obtain ⟨B,ε,hB,hε,he⟩ := uniform_gap hn hk hK h
  let Ω := ({0}ᶜ : Set (Point n))
  have hΩ : shell n a b ⊆ Ω := by
    intro x hx h0
    have hl := ha.trans_le hx.1
    change x = 0 at h0
    rw [h0,ezero] at hl
    exact lt_irrefl _ hl
  have reg (x : Point n) (hx : x ∈ Ω) : Regular k (pole R 0) x :=
    pole_regular R (by rw [sub_zero]; exact epos hx)
  have hs : ContDiffOn ℝ ∞ (pole R 0) Ω :=
    fun x hx => (reg x hx).smooth.contDiffWithinAt
  have hp : HelmholtzEquation k (pole R 0) Ω := fun x hx => (reg x hx).pde
  refine ⟨hne,hK,?_,pole R 0,Ω,B,ε,isOpen_compl_singleton,hΩ,hs,hp,hB,hε,?_⟩
  · intro hc
    let T : HelmholtzTarget n 0 k :=
      ⟨shell n a b,Ω,pole R 0,hne,hK,hΩ,isOpen_compl_singleton,
        hs.of_le (by exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)),
        hs.of_le (by simp),hc,hp⟩
    exact he B le_rfl e.val ((local_synthesis hn 0).2 k hk e.val e.property T ε B hε hB)
  · rintro c hc d m ⟨w⟩
    apply he c hc d
    let W := w.witness
    refine ⟨⟨w.problem,w.fixed_incident,W.solution,W.clearance,
      W.solution.total_smooth.of_le (by simp),hε,?_⟩⟩
    intro α x hx
    have h0 : α.val = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero α.property)
    simp only [JetField.jet,h0,iteratedDirectionalDerivative,List.foldr_nil]
    exact synthesis_value_error w x hx

end Closure
end Passive
end
