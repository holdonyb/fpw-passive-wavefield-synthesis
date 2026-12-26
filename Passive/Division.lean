import Passive
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact

/-! Entire line division for functionals that vanish on the real frequency sphere. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
namespace Passive
namespace Runge
variable {n : ℕ} {K : Set (Point n)} [CompactSpace K] {k : ℝ}
open Complex (I)

/-- Bilinear extension in frequency. No conjugation. -/
abbrev Freq (n : ℕ) := Fin n → ℂ

def embed (ξ : Point n) : Freq n := fun i => (ξ i : ℂ)

def pairing (w z : Freq n) : ℂ := ∑ i, w i * z i

def symbol (k : ℝ) (w : Freq n) : ℂ := (k : ℂ)^2 - pairing w w

def axis (j : Fin n) : Freq n := Pi.single j 1

theorem pair_embed (x y : Point n) :
    pairing (embed x) (embed y) = (dot x y : ℂ) := by simp [pairing, embed, dot]

theorem pair_add (x y z : Freq n) :
    pairing (x + y) z = pairing x z + pairing y z := by
  simp [pairing, add_mul, Finset.sum_add_distrib]

theorem pair_smul (a : ℂ) (x y : Freq n) :
    pairing (a • x) y = a * pairing x y := by
  simp [pairing, mul_assoc, Finset.mul_sum]

theorem pair_comm (x y : Freq n) : pairing x y = pairing y x := by
  simp [pairing, mul_comm]

theorem pair_axis (j : Fin n) (x : Freq n) : pairing (axis j) x = x j := by
  classical
  unfold pairing axis
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

def coord (K : Set (Point n)) (i : Fin n) : C(K, ℂ) :=
  ⟨fun x => (x.val i : ℂ), Complex.continuous_ofReal.comp
    ((continuous_apply i).comp continuous_subtype_val)⟩

def charFun (K : Set (Point n)) [CompactSpace K] (w : Freq n) : C(K, ℂ) :=
  NormedSpace.exp (∑ i, (I * w i) • coord K i)

theorem charFun_apply (w : Freq n) (x : K) :
    charFun K w x = Complex.exp (I * pairing w (embed x.val)) := by
  unfold charFun
  have aux (f : C(K, ℂ)) : NormedSpace.exp f x = Complex.exp (f x) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
      (ContinuousMap.evalCLM ℂ (M := ℂ) x).continuous f
  rw [aux]
  simp [ContinuousMap.sum_apply, coord, pairing, embed, Finset.mul_sum, mul_assoc]

theorem charFun_diff (K : Set (Point n)) [CompactSpace K] :
    Differentiable ℂ (charFun K) := by
  have he : Differentiable ℂ (NormedSpace.exp : C(K,ℂ) → C(K,ℂ)) :=
    fun _ => hasFDerivAt_exp.differentiableAt
  exact he.comp (show Differentiable ℂ
    (fun w : Freq n => ∑ i, (I * w i) • coord K i) from by fun_prop)

abbrev Functional (K : Set (Point n)) [CompactSpace K] := C(K,ℂ) →L[ℂ] ℂ

def transform (L : Functional K) (w : Freq n) : ℂ := L (charFun K w)

theorem transform_diff (L : Functional K) : Differentiable ℂ (transform L) :=
  L.differentiable.comp (charFun_diff K)

def KillsSphere (L : Functional K) (k : ℝ) : Prop :=
  ∀ ξ : Point n, dot ξ ξ = k^2 → transform L (embed ξ) = 0


theorem entire_zero_of_real {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hr : ∀ t : ℝ, f t = 0) (z : ℂ) : f z = 0 := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_ofReal.continuousWithinAt
        (x := (0 : ℝ)) (s := {(0 : ℝ)}ᶜ)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t h using by simpa using h
  exact (show AnalyticOnNhd ℂ f univ from fun x _ => hf.analyticAt x)
    |>.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 0)
      (ht.frequently (Eventually.of_forall hr).frequently) (mem_univ z)

theorem circle_param {a b : ℂ} (h : a^2 + b^2 = 1) :
    ∃ t : ℂ, Complex.cos t = a ∧ Complex.sin t = b := by
  have hp : (a + b * I) * (a - b * I) = 1 := by
    linear_combination h - b^2 * Complex.I_sq
  have hs : a + b * I ≠ 0 := left_ne_zero_of_mul_eq_one hp
  let t := -Complex.log (a + b * I) * I
  have ht : t * I = Complex.log (a + b * I) := by
    simp [t, mul_assoc]
  have h₁ : Complex.cos t + Complex.sin t * I = a + b * I := by
    rw [Complex.cos_add_sin_I, ht, Complex.exp_log hs]
  have h₂ : Complex.cos t - Complex.sin t * I = a - b * I := by
    rw [Complex.cos_sub_sin_I, neg_mul, ht, Complex.exp_neg, Complex.exp_log hs]
    exact inv_eq_of_mul_eq_one_right hp
  refine ⟨t, ?_, mul_right_cancel₀ Complex.I_ne_zero ?_⟩
  · linear_combination h₁/2 + h₂/2
  · linear_combination h₁/2 - h₂/2

theorem KillsSphere.circle {L : Functional K} (hL : KillsSphere L k)
    {u v : Point n} (hu : dot u u = k^2) (hv : dot v v = k^2) (huv : dot u v = 0)
    (t : ℂ) : transform L (Complex.cos t • embed u + Complex.sin t • embed v) = 0 := by
  apply entire_zero_of_real
    (f := fun z => transform L (Complex.cos z • embed u + Complex.sin z • embed v))
  · exact (transform_diff L).comp (show Differentiable ℂ
      (fun z => Complex.cos z • embed u + Complex.sin z • embed v) from by fun_prop)
  intro s
  have he : Complex.cos s • embed u + Complex.sin s • embed v =
      embed (Real.cos s • u + Real.sin s • v) := by
    ext1 i
    simp [embed]
  rw [he]
  apply hL
  have hdot : dot (Real.cos s • u + Real.sin s • v) (Real.cos s • u + Real.sin s • v) =
      Real.cos s^2 * dot u u + Real.sin s^2 * dot v v +
        2 * Real.cos s * Real.sin s * dot u v := by
    simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hdot, hu, hv, huv]
  linear_combination k^2 * Real.cos_sq_add_sin_sq s


def unitAxis (j : Fin n) : Point n := Pi.single j 1

theorem embed_axis (j : Fin n) : embed (unitAxis j) = axis j := by
  ext i
  by_cases h : i = j
  · subst i
    simp [embed, unitAxis, axis]
  · simp [embed, unitAxis, axis, Pi.single_eq_of_ne h]

theorem embed_smul (r : ℝ) (u : Point n) : embed (r • u) = (r : ℂ) • embed u := by
  ext i
  simp [embed]

theorem dot_smul (r : ℝ) (u v : Point n) : dot (r • u) v = r * dot u v := by
  simp [dot, Finset.mul_sum, mul_assoc]

theorem dot_comm (u v : Point n) : dot u v = dot v u := by simp [dot, mul_comm]

theorem dot_scale (r : ℝ) (u : Point n) : dot (r • u) (r • u) = r^2 * dot u u := by
  rw [dot_smul, dot_comm u, dot_smul]
  ring

theorem dot_unitAxis (j : Fin n) (u : Point n) : dot (unitAxis j) u = u j := by
  apply Complex.ofReal_injective
  rw [← pair_embed, embed_axis, pair_axis]
  rfl

theorem dot_unitAxis_self (j : Fin n) : dot (unitAxis j) (unitAxis j) = 1 := by
  rw [dot_unitAxis]
  simp [unitAxis]

theorem KillsSphere.line_zero {L : Functional K} (hL : KillsSphere L k)
    (hk : 0 < k) {u : Point n} {j : Fin n} (hu : u j = 0)
    {b : ℂ} (hb : b^2 + (dot u u : ℂ) = (k : ℂ)^2) :
    transform L (embed u + b • axis j) = 0 := by
  have hkn : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  by_cases hr : euclidean u = 0
  · have hsq : dot u u = 0 := by rw [← euclidean_sq, hr]; norm_num
    rw [hsq, Complex.ofReal_zero, add_zero] at hb
    obtain ⟨c,hc,hc2⟩ : ∃ c : ℝ, b = (c : ℂ) ∧ c^2 = k^2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with h|h
      · exact ⟨k,h,rfl⟩
      · exact ⟨-k,by simpa,by ring⟩
    have he : embed u + b • axis j = embed (u + c • unitAxis j) := by
      rw [hc, ← embed_axis, ← embed_smul]
      ext1 i
      simp [embed]
    rw [he]
    apply hL
    have hm : dot (u + c • unitAxis j) (u + c • unitAxis j) =
        dot u u + 2*c*dot (unitAxis j) u + c^2 * dot (unitAxis j) (unitAxis j) := by
      simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hm, dot_unitAxis, hu, dot_unitAxis_self, hsq, hc2]
    ring
  have hc : ((euclidean u : ℂ) / k)^2 + (b / k)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero _ hkn), one_mul,
      ← Complex.ofReal_pow, euclidean_sq, add_comm]
    exact hb
  obtain ⟨t,ht,hs⟩ := circle_param hc
  have h₁ : dot ((k/euclidean u) • u) ((k/euclidean u) • u) = k^2 := by
    rw [dot_scale, ← euclidean_sq]
    field_simp
  have h₂ : dot (k • unitAxis j) (k • unitAxis j) = k^2 := by
    rw [dot_scale, dot_unitAxis_self, mul_one]
  have h₃ : dot ((k/euclidean u) • u) (k • unitAxis j) = 0 := by
    rw [dot_smul, dot_comm, dot_smul, dot_unitAxis, hu, mul_zero, mul_zero]
  have hz := hL.circle h₁ h₂ h₃ t
  have hrn : (euclidean u : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [ht, hs, embed_smul, embed_smul, embed_axis, Complex.ofReal_div, smul_smul, smul_smul,
    show (euclidean u : ℂ)/k * (k/euclidean u) = 1 by field_simp,
    div_mul_cancel₀ _ hkn, one_smul] at hz
  exact hz


theorem KillsSphere.tangent {L : Functional K} (hL : KillsSphere L k)
    (hk : 0 < k) {u : Point n} {j : Fin n} (hu : u j = 0) (hs : dot u u = k^2) :
    deriv (fun z : ℂ => transform L (embed u + z • axis j)) 0 = 0 := by
  let γ (z : ℂ) := Complex.cos z • embed u + Complex.sin z • embed (k • unitAxis j)
  have hγ : HasDerivAt γ ((k : ℂ) • axis j) 0 := by
    simpa [γ, embed_smul, embed_axis] using
      ((Complex.hasDerivAt_cos 0).smul_const (embed u)).fun_add
        ((Complex.hasDerivAt_sin 0).smul_const (embed (k • unitAxis j)))
  have hv : dot (k • unitAxis j) (k • unitAxis j) = k^2 := by
    rw [dot_scale, dot_unitAxis_self, mul_one]
  have huv : dot u (k • unitAxis j) = 0 := by
    rw [dot_comm, dot_smul, dot_unitAxis, hu, mul_zero]
  have he : transform L ∘ γ = fun _ => 0 := funext (hL.circle hs hv huv)
  have h := ((transform_diff L (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ)
    |>.unique (by rw [he]; exact hasDerivAt_const _ _)
  have hkn : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hz : fderiv ℂ (transform L) (embed u) (axis j) = 0 := by
    simpa [γ, hkn] using h
  have hδ : HasDerivAt (fun z : ℂ => embed u + z • axis j) (axis j) 0 := by
    simpa using (hasDerivAt_const (0 : ℂ) (embed u)).fun_add
      ((hasDerivAt_id' (0 : ℂ)).smul_const (axis j))
  simpa [Function.comp_def, hz] using
    ((transform_diff L (embed u + (0 : ℂ) • axis j)).hasFDerivAt.comp_hasDerivAt 0 hδ).deriv


theorem symbol_normal {u : Point n} {j : Fin n} (hu : u j = 0) (k : ℝ) (z : ℂ) :
    symbol k (embed u + z • axis j) = (k : ℂ)^2 - (dot u u : ℂ) - z^2 := by
  unfold symbol
  rw [pair_add, pair_smul, pair_axis, pair_comm (embed u), pair_add,
    pair_smul, pair_axis, pair_embed]
  simp [embed, hu, axis]
  ring

theorem exists_complex_root (r : ℝ) : ∃ z : ℂ, z^2 = (r : ℂ) := by
  rcases le_total 0 r with h|h
  · exact ⟨Real.sqrt r, by rw [← Complex.ofReal_pow, Real.sq_sqrt h]⟩
  · refine ⟨I * Real.sqrt (-r), ?_⟩
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    simp

/-- The two roots are counted with multiplicity. At tangency the missing
derivative comes from a great circle in the real frequency sphere. -/
theorem KillsSphere.quotient_normal {L : Functional K} (hL : KillsSphere L k)
    (hk : 0 < k) {u : Point n} {j : Fin n} (hu : u j = 0) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z,
      symbol k (embed u + z • axis j) * q z = transform L (embed u + z • axis j) := by
  obtain ⟨a,ha⟩ := exists_complex_root (k^2 - dot u u)
  push_cast at ha
  let f (z : ℂ) := transform L (embed u + z • axis j)
  have hf : Differentiable ℂ f := (transform_diff L).comp
    (show Differentiable ℂ (fun z : ℂ => embed u + z • axis j) from by fun_prop)
  have hfa : f a = 0 := hL.line_zero hk hu (by rw [ha]; ring)
  have hfna : f (-a) = 0 := hL.line_zero hk hu (by rw [neg_sq, ha]; ring)
  have hg : dslope f a (-a) = 0 := by
    by_cases he : a = 0
    · rw [he, neg_zero, dslope_same]
      have h0 : (dot u u : ℂ) = (k : ℂ)^2 := by rw [he] at ha; linear_combination ha
      exact hL.tangent hk hu (by exact_mod_cast h0)
    · have hn : -a-a ≠ 0 := by
        rw [show -a-a = (-2)*a by ring]
        exact mul_ne_zero (by norm_num) he
      have h := sub_smul_dslope f a (-a)
      rw [smul_eq_mul, hfa, hfna, sub_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hn
  refine ⟨fun z => -dslope (dslope f a) (-a) z, ?_, ?_⟩
  · apply Differentiable.neg
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope (univ_mem),
      Complex.differentiableOn_dslope (univ_mem)]
    exact hf.differentiableOn
  intro z
  rw [symbol_normal hu, ← ha]
  have h₁ := sub_smul_dslope f a z
  have h₂ := sub_smul_dslope (dslope f a) (-a) z
  rw [smul_eq_mul, hfa, sub_zero] at h₁
  rw [smul_eq_mul, hg, sub_zero] at h₂
  change _ = f z
  linear_combination h₁ + (z-a)*h₂


def perp (j : Fin n) (ξ : Point n) : Point n := ξ - ξ j • unitAxis j

@[simp] theorem perp_apply (j : Fin n) (ξ : Point n) : perp j ξ j = 0 := by
  simp [perp, unitAxis]

theorem perp_shift (j : Fin n) (ξ : Point n) (r : ℝ) :
    perp j (ξ + r • unitAxis j) = perp j ξ := by
  simp only [perp, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    show unitAxis j j = 1 by simp [unitAxis], mul_one, add_smul]
  abel

def shift (j : Fin n) (ξ : Point n) (z : ℂ) : Freq n :=
  embed ξ + z • axis j

theorem shift_eq (j : Fin n) (ξ : Point n) (z : ℂ) :
    shift j ξ z = embed (perp j ξ) + ((ξ j : ℂ) + z) • axis j := by
  have : embed (perp j ξ) = embed ξ - (ξ j : ℂ) • axis j := by
    rw [← embed_axis, ← embed_smul]
    ext1 i
    simp [perp, embed]
  rw [this, add_smul, shift]
  abel

@[simp] theorem shift_zero (j : Fin n) (ξ : Point n) : shift j ξ 0 = embed ξ := by
  simp [shift]

theorem shift_ofReal (j : Fin n) (ξ : Point n) (r : ℝ) :
    shift j ξ r = embed (ξ + r • unitAxis j) := by
  rw [shift, ← embed_axis, ← embed_smul]
  ext1 i
  simp [embed]

/-- A holomorphic division on each line, compatible with real translations. -/
structure Division (L : Functional K) (k : ℝ) (j : Fin n) where
  q : Point n → ℂ → ℂ
  entire : ∀ ξ, Differentiable ℂ (q ξ)
  divides : ∀ ξ z, symbol k (shift j ξ z) * q ξ z = transform L (shift j ξ z)
  translate : ∀ (ξ : Point n) (r : ℝ), q ξ r = q (ξ + r • unitAxis j) 0

theorem KillsSphere.division {L : Functional K} (hL : KillsSphere L k)
    (hk : 0 < k) (j : Fin n) : Nonempty (Division L k j) := by
  choose f hf hq using (fun u : {v : Point n // v j = 0} =>
    hL.quotient_normal hk (j := j) u.property)
  let p (ξ : Point n) : {v : Point n // v j = 0} := ⟨perp j ξ, perp_apply j ξ⟩
  refine ⟨fun ξ z => f (p ξ) ((ξ j : ℂ) + z), ?_, ?_, ?_⟩
  · intro ξ
    exact (hf (p ξ)).comp (differentiable_const _ |>.add differentiable_id)
  · intro ξ z
    rw [shift_eq]
    exact hq (p ξ) _
  · intro ξ r
    have : p (ξ + r • unitAxis j) = p ξ := Subtype.ext (perp_shift j ξ r)
    rw [this]
    simp [unitAxis]

theorem symbol_roots (k : ℝ) (j : Fin n) (ξ : Point n) :
    ∃ a b : ℂ, ∀ z : ℂ, symbol k (shift j ξ z) = -(z-a)*(z-b) := by
  obtain ⟨w,hw⟩ := exists_complex_root (k^2 - dot (perp j ξ) (perp j ξ))
  push_cast at hw
  refine ⟨w-ξ j,-w-ξ j,fun z => ?_⟩
  rw [shift_eq, symbol_normal (perp_apply j ξ), ← hw]
  ring

theorem safe_circle (a b z : ℂ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 5 ∧ ∀ w ∈ sphere z r, 1 ≤ ‖w-a‖ ∧ 1 ≤ ‖w-b‖ := by
  obtain ⟨r,hr,hr',ha,hb⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 5 ∧ 1 ≤ |r - dist a z| ∧
      1 ≤ |r - dist b z| := by
    rcases le_total (dist a z) 2 with h|h
    · rcases le_total (dist b z) 4 with i|i
      · exact ⟨5,by norm_num,by norm_num,by rw [le_abs]; left; linarith,by rw [le_abs]; left; linarith⟩
      · exact ⟨3,by norm_num,by norm_num,by rw [le_abs]; left; linarith,by rw [le_abs]; right; linarith⟩
    · rcases le_total 2 (dist b z) with i|i
      · exact ⟨1,by norm_num,by norm_num,by rw [le_abs]; right; linarith,by rw [le_abs]; right; linarith⟩
      · rcases le_total (dist a z) 4 with l|l
        · exact ⟨5,by norm_num,by norm_num,by rw [le_abs]; left; linarith,by rw [le_abs]; left; linarith⟩
        · exact ⟨3,by norm_num,by norm_num,by rw [le_abs]; right; linarith,by rw [le_abs]; left; linarith⟩
  refine ⟨r,hr,hr',fun w hw => ?_⟩
  rw [mem_sphere] at hw
  rw [← hw] at ha hb
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact ⟨ha.trans (abs_dist_sub_le w a z), hb.trans (abs_dist_sub_le w b z)⟩


theorem shift_pair (j : Fin n) (ξ y : Point n) (z : ℂ) :
    pairing (shift j ξ z) (embed y) = (dot ξ y : ℂ) + z * y j := by
  rw [shift, pair_add, pair_smul, pair_axis, pair_embed]
  rfl

theorem norm_charFun_shift (j : Fin n) (ξ : Point n) (z : ℂ) (x : K) :
    ‖charFun K (shift j ξ z) x‖ = Real.exp (-z.im * x.val j) := by
  rw [charFun_apply, shift_pair, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem norm_charFun_real (ξ : Point n) (x : K) :
    ‖charFun K (embed ξ) x‖ = 1 := by
  rw [charFun_apply, pair_embed, Complex.norm_exp]
  simp

variable {L : Functional K} {j : Fin n}

theorem Division.bound (D : Division L k j) {R : ℝ}
    (hKR : ∀ x : K, |x.val j| ≤ R) (ξ : Point n) (z : ℂ) :
    ‖D.q ξ z‖ ≤ ‖L‖ * Real.exp ((|z.im| + 5) * R) := by
  obtain ⟨a,b,hfactor⟩ := symbol_roots k j ξ
  obtain ⟨r,hr,hr',hc⟩ := safe_circle a b z
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := ball z r) isBounded_ball (D.entire ξ).diffContOnCl _
    (subset_closure (mem_ball_self hr))
  intro w hw
  have hs := frontier_ball_subset_sphere hw
  obtain ⟨ha,hb⟩ := hc w hs
  have hwz : |w.im| ≤ |z.im|+5 := by
    have h : |w.im - z.im| ≤ r := by
      simpa [← dist_eq_norm, mem_sphere.mp hs] using (Complex.abs_im_le_norm (w-z))
    calc
      |w.im| ≤ |z.im| + |w.im - z.im| := by
        simpa only [add_sub_cancel] using abs_add_le (z.im) (w.im-z.im)
      _ ≤ _ := by linarith
  have hsym : 1 ≤ ‖symbol k (shift j ξ w)‖ := by
    rw [hfactor, norm_mul, norm_neg]
    exact one_le_mul_of_one_le_of_one_le ha hb
  calc
    ‖D.q ξ w‖ ≤ ‖symbol k (shift j ξ w) * D.q ξ w‖ := by
      rw [norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hsym
    _ = ‖L (charFun K (shift j ξ w))‖ := by rw [D.divides]; rfl
    _ ≤ _ := by
      refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((ContinuousMap.norm_le _ (Real.exp_pos _).le).mpr ?_) (norm_nonneg L))
      intro x
      rw [norm_charFun_shift, Real.exp_le_exp]
      apply (le_abs_self _).trans
      rw [abs_mul, abs_neg]
      exact mul_le_mul hwz (hKR x) (abs_nonneg _) (by positivity)

theorem continuous_shift (j : Fin n) (z : ℂ) : Continuous (fun ξ : Point n => shift j ξ z) := by
  unfold shift embed
  fun_prop

theorem continuous_symbol (k : ℝ) : Continuous (symbol (n := n) k) := by
  unfold symbol pairing
  fun_prop

theorem Division.measurable (D : Division L k j) (z : ℂ) :
    Measurable (fun ξ => D.q ξ z) := by
  apply measurable_of_tendsto_metrizable' (f := fun w ξ =>
    transform L (shift j ξ w) / symbol k (shift j ξ w)) (𝓝[≠] z)
  · intro w
    exact ((transform_diff L).continuous.comp (continuous_shift j w)).measurable.div
      ((continuous_symbol k).comp (continuous_shift j w)).measurable
  rw [tendsto_pi_nhds]
  intro ξ
  obtain ⟨a,b,hfactor⟩ := symbol_roots k j ξ
  have away (r : ℂ) : ∀ᶠ w in 𝓝[≠] z, w ≠ r := by
    by_cases h : z = r
    · subst r
      exact self_mem_nhdsWithin
    exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h)
  apply (((D.entire ξ).continuous.continuousWithinAt (x := z) (s := {z}ᶜ)).tendsto).congr'
  filter_upwards [away a, away b] with w ha hb
  have hn : symbol k (shift j ξ w) ≠ 0 := by
    rw [hfactor]
    exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr ha)) (sub_ne_zero.mpr hb)
  exact (eq_div_iff hn).mpr ((mul_comm _ _).trans (D.divides ξ w))

end Runge
end Passive
end
