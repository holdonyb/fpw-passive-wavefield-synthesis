import Passive.Dirichlet

/-! A common radial decay estimate for a fixed ball of any positive radius. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Cavity
open Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

def wt (x : Point n) := euclidean x ^ spread n

lemma wt_nonneg (x : Point n) : 0 ≤ wt x := Real.rpow_nonneg (enn _) _

lemma moving_norm {ι : Type*} {l : Filter ι} {B : ℝ} {x z : ι → Point n}
    {g : ℝ → ℂ} {a : ℂ}
    (h : Tendsto (fun r => outgoingScale n k r * g r) atTop (𝓝 a))
    (hx : Tendsto (fun i => euclidean (x i)) l atTop)
    (hz : ∀ᶠ i in l, euclidean (z i) ≤ B) :
    Tendsto (fun i => wt (x i) * ‖g (euclidean (x i-z i))‖) l (𝓝 ‖a‖) := by
  have hf := farSub hx hz
  have hr := (farRatio hx hz).rpow_const (p := spread n) (.inl one_ne_zero)
  have ht := hr.mul (h.comp hf).norm
  rw [Real.one_rpow, one_mul] at ht
  apply ht.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply] at hi ⊢
  rw [norm_mul, scaleNorm _ _ (enn _), Real.div_rpow (enn _) hi.le,
    ← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hi _).ne']
  rfl

def Fast (u : Point n → ℂ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in infinityE n, wt x * ‖u x‖ ≤ C

lemma fast_pole (R : Radial n k) (z : Point n) : Fast (pole R z) := by
  obtain ⟨C,_,B,h⟩ := Conservation.pole_bound R z
  exact ⟨C,farCriterion.mpr ⟨B,fun x hx => (h x hx).1⟩⟩

variable {u v : Point n → ℂ}

lemma weighted_add {a b : ℂ} {x : Point n} {M N : ℝ} (ha : wt x * ‖a‖ ≤ M)
    (hb : wt x * ‖b‖ ≤ N) : wt x * ‖a+b‖ ≤ M+N := by
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (wt_nonneg x)).trans
  rw [mul_add]
  exact add_le_add ha hb

lemma weighted_mul {a : ℂ} {x : Point n} {M : ℝ} (ha : wt x * ‖a‖ ≤ M) (b : ℂ) :
    wt x * ‖b*a‖ ≤ ‖b‖*M := by
  rw [norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)

lemma Fast.add (hu : Fast u) (hv : Fast v) : Fast (fun y => u y + v y) := by
  obtain ⟨M,hm⟩ := hu
  obtain ⟨N,hn⟩ := hv
  refine ⟨M+N,?_⟩
  filter_upwards [hm,hn] with x h h' using weighted_add h h'

lemma Fast.mul (hu : Fast u) (a : ℂ) : Fast (fun y => a * u y) := by
  obtain ⟨M,hm⟩ := hu
  exact ⟨‖a‖*M,hm.mono fun _ h => weighted_mul h a⟩

lemma fast_zero : Fast (fun _ : Point n => 0) :=
  ⟨0, Eventually.of_forall fun x => by simp⟩

lemma Fast.sum {ι : Type*} {F : ι → Point n → ℂ} (s : Finset ι)
    (hF : ∀ i ∈ s, Fast (F i)) : Fast (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fast_zero (n := n)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hF i (Finset.mem_insert_self _ _)).add (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

lemma uniform_pole (R : Radial n k) (b : Ball n) :
    ∃ M N : ℝ, ∀ᶠ x in infinityE n, ∀ z : Sph n,
      wt x * ‖pole R (rim b z.val) x‖ ≤ M ∧
      wt x * ‖D z.val (pole R (rim b z.val)) x‖ ≤ N := by
  let l := comap (fun p : Point n × Sph n => euclidean p.1) atTop
  have hx : Tendsto (fun p : Point n × Sph n => euclidean p.1) l atTop := tendsto_comap
  have hz := Eventually.of_forall (f := l) (fun p => rimBound b p.2)
  have hf := moving_norm R.far (x := fun p : Point n × Sph n => p.1) (z := fun p : Point n × Sph n => rim b p.2.val) hx hz
  have hd := moving_norm R.farD (x := fun p : Point n × Sph n => p.1) (z := fun p : Point n × Sph n => rim b p.2.val) hx hz
  refine ⟨‖R.c‖+1,‖I*k*R.c‖+1,farUniform (α := Sph n) ?_⟩
  filter_upwards [hf.eventually_le_const (lt_add_one _),hd.eventually_le_const (lt_add_one _),
    farOutside b (x := fun p : Point n × Sph n => p.1) hx] with p h₁ h₂ ho
  change wt p.1 * ‖deriv R.f (euclidean (p.1 - rim b p.2.val))‖ ≤ _ at h₂
  refine ⟨h₁,le_trans ?_ h₂⟩
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg _)
  have hp := rimAway ho p.2
  rw [pole_d R hp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) ((cs _ _).trans (by rw [rayLen hp,ue,one_mul]))

variable (R : Radial n k) (S : SphereData n) (b : Ball n)

lemma fast_avg (f : Density n) : Fast (avg S f (surface R b)) := by
  obtain ⟨M,N,h⟩ := uniform_pole R b
  obtain ⟨L,g⟩ := fast_pole R b.center
  let C := ‖dipWt n b.radius‖ * N + ‖monoWt n b.radius‖ * M + ‖centWt R b.radius‖ * L
  refine ⟨C * ‖f‖,?_⟩
  filter_upwards [h,g,goFar.eventually (eventually_gt_atTop 0)] with x hx hg hp
  have hw : 0 < wt x := Real.rpow_pos_of_pos hp _
  have hb (u : Sph n) : ‖surface R b (x,u.val)‖ ≤ C / wt x := by
    rw [le_div_iff₀ hw,mul_comm]
    exact weighted_add (weighted_add (weighted_mul (hx u).2 (dipWt n b.radius))
      (weighted_mul (hx u).1 (monoWt n b.radius))) (weighted_mul hg (centWt R b.radius))
  apply (mul_le_mul_of_nonneg_left (avgBound S f hb) hw.le).trans_eq
  rw [← mul_assoc,mul_div_cancel₀ _ hw.ne']
end Cavity
end Passive
end
