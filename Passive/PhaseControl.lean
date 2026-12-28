import Passive.AddBalls

/-! A pair of bounded translations approximates any continuously weighted plane wave, including incidence. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Move
open Physical Physical.Layer
open Cavity
variable {n : ℕ} {k : ℝ}

open Equal Size
variable {X : Type} [TopologicalSpace X] [CompactSpace X] {K : Set (Point n)}
  {d a y : Point n} {ε : ℝ}

/-- Each wave can be approximated with a direction admitting a phase
control. The scalar weight absorbs the perturbation of the sample radius. -/
lemma pilot (hn : 2 ≤ n) (k : ℝ) (hd : dot d d = 1) (ha : dot a a = 1)
    (hK : IsCompact K) (β : ℂ) (he : 0 < ε) :
    ∃ (v y : Point n) (w : ℂ), dot v v = 1 ∧ 0 < dot (d-v) y ∧
      ∀ x ∈ K, ‖w * planeWave k v x - β * planeWave k a x‖ ≤ ε := by
  let η := ε / (‖β‖+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨Q,⟨hb,c,hc,hs⟩,hq⟩ := Physical.Beam.exists_safe hn hd ha hK hη k
  have hy : Q.b ∈ Q.full := left_mem_Icc.mpr fun i => le_add_of_nonneg_right Q.hp.le
  have hp := Physical.Beam.band_pos (hb hy)
  refine ⟨-ray Q.b,Q.b,β * Physical.Beam.weight Q.b,?_,?_,?_⟩
  · simpa [dot] using rayDot hp
  · have ht : dot (-ray Q.b) Q.b = -euclidean Q.b := by
      rw [Runge.dot_comm]
      simpa [dot] using congrArg Neg.neg (rayself hp)
    rw [dotMinus,ht,sub_neg_eq_add,add_comm]
    exact hc.trans_le (hs _ hy)
  intro x hx
  rw [mul_assoc,← mul_sub,norm_mul]
  apply le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hq _ hy x hx).le
    (norm_nonneg _) (by positivity))
  exact (mul_div_cancel₀ _ (by positivity)).le

def offset (k : ℝ) (d a y : Point n) (t : ℝ) := (t / (k * dot (d-a) y)) • y

lemma relative_phase (hk : 0 < k) (hy : 0 < dot (d-a) y) (t : ℝ) (x : Point n) :
    planeWave k d (offset k d a y t) * planeWave k a (x-offset k d a y t) =
      cis 1 t * planeWave k a x := by
  simp only [planeWave,cis,← Complex.exp_add,dotDiff,offset,dotScale]
  rw [dotMinus] at hy ⊢
  push_cast
  have hn : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hh : (dot d y : ℂ) - dot a y ≠ 0 := by exact_mod_cast hy.ne'
  congr 1
  field_simp
  ring

def Approx (k : ℝ) (d : Point n) (K : Set (Point n)) (F : X → Point n → ℂ) :=
  ∀ ρ : ℝ, 0 < ρ → ∀ ε : ℝ, 0 < ε → ∃ H, Mobile ρ k d H ∧ ∀ t x, x ∈ K → ‖H t x - F t x‖ ≤ ε

lemma phase_approx (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1) (ha : dot a a = 1)
    (hK : IsCompact K) (β : ℂ) {f : X → ℝ} (hf : Continuous f) :
    Approx k d K (fun t x => cis 1 (f t) * (β * planeWave k a x)) := by
  intro ρ hρ e he
  obtain ⟨v,y,w,hv,hy,hc⟩ := pilot hn k hd ha hK β (half_pos he)
  let z := fun t => offset k d v y (f t)
  have hz : Continuous z := by unfold z offset; fun_prop
  obtain ⟨B,hB,hb⟩ := ebound (isCompact_range hz)
  have hs (t) : euclidean (z t) ≤ B := hb _ (mem_range_self t)
  obtain ⟨R,_,hr⟩ := ebound hK
  obtain ⟨H,hH,hu⟩ := lift_plane hn hk hd hρ hv (regcompact n (R+B)) w (half_pos he)
  refine ⟨_,carry_mobile hn hk hH hz hB.le hs,fun t x hx => ?_⟩
  have hm : x-z t ∈ region n (R+B) := by
    change euclidean (x-z t) ≤ R+B
    linarith [hr x hx,hs t,(le_abs_self _).trans (ediff x (z t))]
  have heq : planeWave k d (z t) * (w * planeWave k v (x-z t)) =
      cis 1 (f t) * (w * planeWave k v x) := by
    rw [mul_left_comm,relative_phase hk hy, mul_left_comm w]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (cis 1 (f t) * (w * planeWave k v x)) _).trans
  rw [← mul_sub (cis 1 (f t)),norm_mul,cisNorm,one_mul,← heq,
    carry,← mul_sub,norm_mul,planeNorm,one_mul]
  exact (add_le_add (hu _ hm) (hc x hx)).trans_eq (add_halves _)

lemma two_phases {r c : ℝ} (hr : 0 < r) (hc : |c| ≤ r) :
    let t := Real.arccos (c/r)
    (cis 1 t + cis 1 (-t)) * ((r:ℂ)/2) = c := by
  have h : Real.cos (Real.arccos (c/r)) = c/r :=
    Real.cos_arccos ((le_div_iff₀ hr).mpr (by linarith [(abs_le.mp hc).1]))
      ((div_le_iff₀ hr).mpr (by linarith [(abs_le.mp hc).2]))
  dsimp only
  have ht := congrArg Complex.ofReal h
  rw [Complex.ofReal_cos,Complex.cos,Complex.ofReal_div] at ht
  simp only [cis,Complex.ofReal_neg,Complex.ofReal_one,mul_one]
  rw [mul_comm I,mul_comm I,← mul_div_assoc,← div_mul_eq_mul_div,ht,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]

variable {F G : X → Point n → ℂ}

omit [CompactSpace X] in
lemma Approx.add (hn : 2 ≤ n) (hk : 0 < k)
    (h : Approx k d K F) (g : Approx k d K G) :
    Approx k d K (fun t x => F t x + G t x) := by
  intro ρ hρ e he
  obtain ⟨U,hU,hu⟩ := h ρ hρ _ (half_pos he)
  obtain ⟨V,hV,hv⟩ := g ρ hρ _ (half_pos he)
  exact ⟨_,hU.add hn hk hV,fun t x hx =>
    (Gap.sumLip (hu t x hx) (hv t x hx)).trans_eq (add_halves _)⟩

lemma scaled_wave (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1) (ha : dot a a = 1)
    (hK : IsCompact K) (β : ℂ) {f : X → ℝ} (hf : Continuous f) :
    Approx k d K (fun t x => (f t:ℂ) * (β * planeWave k a x)) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let r := |C|+1
  have hr : 0 < r := by unfold r; positivity
  let φ := fun t => Real.arccos (f t / r)
  have hc : Continuous φ := Real.continuous_arccos.comp (hf.div_const _)
  let w := (r:ℂ)/2 * β
  have h₁ := phase_approx hn hk hd ha hK w hc
  have h₂ := phase_approx hn hk hd ha hK w hc.neg
  convert h₁.add hn hk h₂ using 1
  funext t x
  have hb : |f t| ≤ r := (hC t (mem_univ _)).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  unfold w φ
  rw [← add_mul,← mul_assoc,← mul_assoc,← mul_assoc,two_phases hr hb]

omit [CompactSpace X] in
lemma Approx.sum (hn : 2 ≤ n) (hk : 0 < k) {ι : Type}
    (S : Finset ι) (V : ι → X → Point n → ℂ)
    (h : ∀ i ∈ S, Approx k d K (V i)) :
    Approx k d K (fun t x => ∑ i ∈ S, V i t x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro ρ hρ e he
    exact ⟨_,mobile_const (X := X) hn hk (zero_achievable ρ k d),
      fun _ _ _ => by simpa using he.le⟩
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hn hk
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma scaled_packet (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hK : IsCompact K) (P : WavePacket n) {f : X → ℝ} (hf : Continuous f) :
    Approx k d K (fun t x => (f t:ℂ) * Runge.packet P k x) := by
  simp_rw [Runge.packet,Finset.mul_sum]
  exact Approx.sum hn hk _ _ fun i _ => scaled_wave hn hk hd (P.unit i) hK _ hf
end Move
end Passive
end
