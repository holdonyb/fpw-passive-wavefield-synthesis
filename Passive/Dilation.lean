import Passive.PositiveFill

/-! A sign obstruction for simultaneous value and radial derivative approximation. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Sharp
open Cavity
open Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

open Conservation Conservation.Outer Closure
variable {a b r t : ℝ} {u v : Point n → ℂ} {x y : Point n} {m : ℕ} {K U : Set (Point n)}

def enlarge (y : Point n) (t : ℝ) (z : Point n) := y + (1+t) • (z-y)

lemma enlarge_add (y : Point n) (t : ℝ) (z : Point n) :
    enlarge y t z = z + t • (z-y) := by
  rw [enlarge,add_smul,one_smul]
  abel

lemma enlarge_diff (y : Point n) (t : ℝ) (x : Point n) :
    HasFDerivAt (enlarge y t) ((1+t) • ContinuousLinearMap.id ℝ (Point n)) x :=
  (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).const_smul (1+t)).const_add y

lemma enlarge_first (hu : Differentiable ℝ u) (y : Point n) (t : ℝ) (i : Fin n) :
    directionalDerivative i (u ∘ enlarge y t) =
    fun x => (1+t) • (directionalDerivative i u (enlarge y t x)) := by
  funext x
  rw [directionalDerivative, fderiv_comp x (hu _) (enlarge_diff y t x).differentiableAt,
    (enlarge_diff y t x).fderiv,ContinuousLinearMap.comp_apply]
  exact map_smul (fderiv ℝ u (enlarge y t x)) (1+t) (Pi.single i 1)

lemma enlarge_second (hu : ContDiff ℝ 2 u) (y : Point n) (t : ℝ) (i : Fin n) (x : Point n) :
    secondDirectionalDerivative i (u ∘ enlarge y t) x =
    ((1+t:ℝ):ℂ)^2 * secondDirectionalDerivative i u (enlarge y t x) := by
  have hd := direction_diff hu i
  have h : DifferentiableAt ℝ (directionalDerivative i u ∘ enlarge y t) x :=
    (hd _).comp x (enlarge_diff y t x).differentiableAt
  rw [secondDirectionalDerivative,enlarge_first (hu.differentiable (by norm_num))]
  change fderiv ℝ (fun z => (1+t) • (directionalDerivative i u ∘ enlarge y t) z) x
    (Pi.single i 1) = _
  rw [fderiv_fun_const_smul h]
  change (1+t) • directionalDerivative i (directionalDerivative i u ∘ enlarge y t) x = _
  simp only [enlarge_first hd,Complex.real_smul,← mul_assoc,← sq]
  rfl

lemma enlarge_pde (hu : ContDiff ℝ 2 u) (he : HelmholtzEquation k u univ)
    (y : Point n) (t : ℝ) : HelmholtzEquation ((1+t)*k) (u ∘ enlarge y t) univ := by
  intro x _
  have hh := he (enlarge y t x) (mem_univ _)
  simp only [HelmholtzOperator,laplacian,enlarge_second hu,← Finset.mul_sum,
    Function.comp_apply,Complex.ofReal_mul] at hh ⊢
  linear_combination ((1+t:ℝ):ℂ)^2 * hh

lemma enlarge_sign (hK : IsCompact K) (hu : ContDiff ℝ 2 u)
    (h : ∀ z ∈ K, 0 < (D (z-y) u z).re) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ K, 0 < (u (enlarge y t z) - u z).re := by
  let f (p : Point n × ℝ) := (D (p.1-y) u (p.1+p.2 • (p.1-y))).re
  have hf : Continuous f := by
    apply Complex.continuous_re.comp
    exact ((hu.continuous_fderiv (by norm_num)).comp
      (show Continuous (fun p : Point n × ℝ => p.1+p.2 • (p.1-y)) by fun_prop)).clm_apply
      (continuous_fst.sub continuous_const)
  have hs : K ×ˢ ({0} : Set ℝ) ⊆ {p | 0 < f p} := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    obtain rfl : t = 0 := ht
    simpa [f] using h z hz
  obtain ⟨a,b,_,hb,ha,h₀,hv⟩ := generalized_tube_lemma hK isCompact_singleton
    (isOpen_lt continuous_const hf) hs
  obtain ⟨r,hr,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (show b ∈ 𝓝[>] (0:ℝ) from mem_nhdsWithin_of_mem_nhds (hb.mem_nhds (h₀ (mem_singleton 0))))
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht z hz
  obtain ⟨c,hc,he⟩ := mvt ht.1
    (fun s _ => along (hu.differentiable (by norm_num)) z (z-y) s)
  have hh : 0 < f (z,c) := hv (mk_mem_prod (ha hz) (hb' ⟨hc.1,hc.2.trans ht.2⟩))
  rw [enlarge_add,Complex.sub_re]
  simp only [zero_smul,add_zero,sub_zero] at he
  exact he.symm ▸ mul_pos hh ht.1

/-- At sufficiently low frequency a global field cannot point strictly upwards
on K in every ray direction from an interior point of the filled set. -/
theorem no_growth (hn : 2 ≤ n) (hk : 0 < k) (hK : IsCompact K) (hy : y ∈ filled K)
    (hB : ∀ x ∈ filled K, euclidean x ≤ b) (hsmall : k * b < Real.pi / 2)
    (hu : ContDiff ℝ 2 u) (he : HelmholtzEquation k u univ)
    (h₀ : ∀ z ∈ K, 0 < (u z).re) (h₁ : ∀ z ∈ K, 0 < (D (z-y) u z).re) : False := by
  have hp := low_freq hn hk hK hB hsmall hu (fun z _ => by rw [he z (mem_univ _)]; simp) h₀
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), (1+t)*k*b < Real.pi / 2 := by
    have hf : Continuous (fun t : ℝ => (1+t)*k*b) := by fun_prop
    exact (hf.continuousAt.eventually
      (gt_mem_nhds (show (1+(0:ℝ))*k*b < Real.pi / 2 by simpa using hsmall))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨t,ht0,ht',hs⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (ht.and (enlarge_sign hK hu h₁))).exists
  have hf : ContDiff ℝ 2 (u ∘ enlarge y t) := hu.comp (by unfold enlarge; fun_prop)
  let s := (1+t)*k
  have hsk : k < s := by unfold s; nlinarith
  have hs' : ∀ z ∈ filled K,
      (HelmholtzOperator s (fun w => u (enlarge y t w) - u w) z).re ≤ 0 := by
    intro z hz
    change (HelmholtzOperator s (fun w => (u ∘ enlarge y t) w - u w) z).re ≤ 0
    rw [op_sub hf hu,enlarge_pde hu he y t z (mem_univ _),zero_sub,Complex.neg_re]
    have hh : HelmholtzOperator s u z = (((s^2-k^2:ℝ):ℂ)) * u z := by
      simp only [HelmholtzOperator,Complex.ofReal_sub,Complex.ofReal_pow]
      have hz' := he z (mem_univ _)
      unfold HelmholtzOperator at hz'
      linear_combination hz'
    rw [hh,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr (by gcongr)) (hp z hz).le)
  have hf' := low_freq hn (hk.trans hsk) hK hB ht' (hf.sub hu) hs' hs y hy
  simp [Function.comp, enlarge] at hf'
end Sharp
end Passive
end
