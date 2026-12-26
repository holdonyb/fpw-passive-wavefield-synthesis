import Passive.SphereBoundary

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

/-! # Continuity under a variable kernel with uniformly bounded mass -/

def layer (K : Point n → Sph n → ℝ) (J : Point n × Sph n → ℂ)
    (x : Point n) (u : Sph n) : ℂ := (K x u : ℂ) * J (x,u)

theorem layer_integrable {μ : Measure (Sph n)} {K : Point n → Sph n → ℝ}
    {J : Point n × Sph n → ℂ} (hJ : Continuous J) {x : Point n}
    (h : MassBound μ (K x)) : Integrable (layer K J x) μ := by
  have hc : Continuous (fun u => J (x,u)) := hJ.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact (h.integrable.ofReal (𝕜 := ℂ)).mul_bdd hc.aestronglyMeasurable
    (ae_of_all _ fun u => hM u (mem_univ _))

theorem layer_tube {K : Point n → Sph n → ℝ} {J : Point n × Sph n → ℂ}
    (hJ : Continuous J) (v : Sph n) (hz : J (v.val,v) = 0)
    (hk : ∀ u : Sph n, u ≠ v →
      ContinuousAt (fun p : Point n × Sph n => K p.1 p.2) (v.val,u))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x in 𝓝 v.val, ∀ u : Sph n,
      ‖layer K J x u - layer K J v.val u‖ ≤ δ * (|K x u| + |K v.val u| + 1) := by
  let A := {p : Point n × Sph n |
    ‖layer K J p.1 p.2 - layer K J v.val p.2‖ ≤ δ * (|K p.1 p.2| + |K v.val p.2| + 1)}
  let base := fun p : Point n × Sph n => (v.val,p.2)
  have hb : Continuous base := continuous_const.prodMk continuous_snd
  have ha : ({v.val} : Set (Point n)) ×ˢ (univ : Set (Sph n)) ⊆ interior A := by
    rintro ⟨x,u⟩ ⟨hx,-⟩
    change x = v.val at hx
    subst x
    rw [mem_interior_iff_mem_nhds]
    by_cases h : u = v
    · subst u
      have h1 := hJ.norm.continuousAt.eventually_lt (continuousAt_const (y := δ))
        (show ‖J (v.val,v)‖ < δ by simpa [hz] using hd)
      have h2 := (hJ.comp hb).norm.continuousAt.eventually_lt
        (continuousAt_const (y := δ)) (show ‖J (base (v.val,v))‖ < δ by simpa [base,hz] using hd)
      filter_upwards [h1,h2] with p h1' h2'
      change ‖J p‖ < δ at h1'
      change ‖J (v.val,p.2)‖ < δ at h2'
      apply (norm_sub_le _ _).trans
      simp only [layer, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_left h1'.le (abs_nonneg (K p.1 p.2)),
        mul_le_mul_of_nonneg_left h2'.le (abs_nonneg (K v.val p.2))]
    · have hc : ContinuousAt (fun p : Point n × Sph n => layer K J p.1 p.2) (v.val,u) :=
        (Complex.continuous_ofReal.continuousAt.comp (hk u h)).mul hJ.continuousAt
      have hc' : ContinuousAt (fun p : Point n × Sph n => layer K J v.val p.2) (v.val,u) :=
        hc.comp (f := base) (x := (v.val,u)) hb.continuousAt
      have he := (hc.sub hc').norm.eventually_lt (continuousAt_const (y := δ)) (by simpa using hd)
      filter_upwards [he] with p hp
      exact hp.le.trans (le_mul_of_one_le_right hd.le
        (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))))
  obtain ⟨a,b,oa,_,va,ub,ab⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior ha
  filter_upwards [oa.mem_nhds (va (mem_singleton _))] with x hx u
  exact (interior_subset (s := A)) (ab (show (x,u) ∈ a ×ˢ b from ⟨hx,ub (mem_univ _)⟩))

theorem layer_limit {μ : Measure (Sph n)} [IsProbabilityMeasure μ]
    {K : Point n → Sph n → ℝ} {J : Point n × Sph n → ℂ}
    (hJ : Continuous J) (v : Sph n) (hz : J (v.val,v) = 0)
    (hk : ∀ u : Sph n, u ≠ v →
      ContinuousAt (fun p : Point n × Sph n => K p.1 p.2) (v.val,u))
    (hb : ∀ {x : Point n}, 1 ≤ euclidean x → MassBound μ (K x)) :
    Tendsto (fun x => ∫ u, layer K J x u ∂μ)
      (𝓝[{x | 1 ≤ euclidean x}] v.val) (𝓝 (∫ u, layer K J v.val u ∂μ)) := by
  have hv := hb (sph_unit v).ge
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / 4
  have hd : 0 < δ := by unfold δ; positivity
  have ht := layer_tube hJ v hz hk hd
  filter_upwards [self_mem_nhdsWithin, ht.filter_mono nhdsWithin_le_nhds] with x hx ha
  have hx' := hb (show 1 ≤ euclidean x from hx)
  rw [dist_eq_norm_sub, ← integral_sub (layer_integrable hJ hx') (layer_integrable hJ hv)]
  have hi : Integrable (fun u => K x u + K v.val u) μ := hx'.integrable.add hv.integrable
  have hj := integrable_const (μ := μ) (1:ℝ)
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le
    (g := fun u => δ * (K x u + K v.val u + 1)) ((hi.add hj).const_mul δ) (ae_of_all _ fun u => ?_)) ?_
  · simpa only [abs_of_nonneg (hx'.nonneg u), abs_of_nonneg (hv.nonneg u)] using ha u
  · rw [integral_const_mul, integral_add hi hj,
        integral_add hx'.integrable hv.integrable]
    simp only [integral_const, probReal_univ, one_smul]
    have hsum := add_le_add hx'.bound hv.bound
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add_left hsum (1:ℝ)) hd.le,
      show δ = ε/4 from rfl]

def sep (p : Point n × Sph n) := euclidean (p.1-p.2.val)
def amp (B : ℝ → ℂ) (φ : Sph n → ℂ) (p : Point n × Sph n) := B (sep p) * φ p.2

theorem sep_cont : Continuous (sep (n := n)) :=
  econt.comp (continuous_fst.sub (continuous_subtype_val.comp continuous_snd))

theorem sep_self (v : Sph n) : sep (v.val,v) = 0 := by
  simp [sep, euclidean, dot]

theorem sep_ne (v u : Sph n) (h : u ≠ v) : sep (v.val,u) ≠ 0 := by
  intro hz
  change euclidean (v.val-u.val) = 0 at hz
  rw [← norm_embed, norm_eq_zero] at hz
  apply h
  apply Subtype.ext
  funext i
  have he := congrArg (fun x : Space n => x i) hz
  change v.val i - u.val i = 0 at he
  exact (sub_eq_zero.mp he).symm

theorem amp_cont {B : ℝ → ℂ} {φ : Sph n → ℂ} (hB : ContinuousOn B (Ici 0))
    (hφ : Continuous φ) : Continuous (amp B φ) :=
  (hB.comp_continuous sep_cont (fun _ => nonneg _)).mul (hφ.comp continuous_snd)

theorem off_diag_weak (v u : Sph n) (h : u ≠ v) :
    ContinuousAt (fun p : Point n × Sph n => weak p.1 p.2) (v.val,u) :=
  (sep_cont.pow _).continuousAt.inv₀ (pow_ne_zero _ (sep_ne v u h))

theorem off_diag_poisson (v u : Sph n) (h : u ≠ v) :
    ContinuousAt (fun p : Point n × Sph n => poisson p.1 p.2) (v.val,u) := by
  have hc : Continuous (fun p : Point n × Sph n => dot p.1 p.1 - 1) := by
    unfold dot
    fun_prop
  exact hc.continuousAt.div (sep_cont.pow _).continuousAt (pow_ne_zero _ (sep_ne v u h))

end Spherical
end Physical
end Passive
end
