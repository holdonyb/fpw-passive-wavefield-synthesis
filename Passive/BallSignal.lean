import Passive.AngularMultiplier

/-! A nonempty finite array has a nontrivial response functional at every positive frequency. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Size
open Physical Physical.Layer
open Cavity Conservation Conservation.Outer Boundary Sharp Closure Equal
variable {n : ℕ} {k : ℝ}
variable {t a b : ℝ} {u : Point n → ℂ} {A : Rig n} {d : Point n}

/-- A response has such a description on its far region. The chosen
functional need not be canonical off the subspace of Helmholtz tests. -/
structure Sensor (R : Radial n k) (u : Point n → ℂ) (b : ℝ)
    (F : StrongDual ℂ (Window n b)) : Prop where
  pos : 0 < b
  active : ∃ z, dot z z = 1 ∧ F (plane k b z) ≠ 0
  point : ∀ y : Point n, b+1 < euclidean y → ∀ v : Window n b,
    (∀ z, v z = pole R y z.val) → F v = u y

lemma never_quiet (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hA : A.config.balls ≠ []) (B : ℝ) :
    ∃ y, B < euclidean y ∧ (lift A hn hk (A.input k d)).f y ≠ 0 := by
  obtain ⟨C,hc⟩ := farCriterion.mp A.eventuallyZone
  let t := |C| + |B| + 1
  have ht : 0 < t := by unfold t; positivity
  have hx : euclidean (t • d) = t := source_length hd ht
  have hy : C < euclidean (t • d) := by rw [hx]; unfold t; linarith [le_abs_self C,abs_nonneg B]
  have hb : B < euclidean (t • d) := by rw [hx]; unfold t; linarith [le_abs_self B,abs_nonneg C]
  let D := driver A hn hk
  let S := Finish.solution D hk hd (driver_exact A hn hk)
  by_contra! h
  apply no_entire hn S hA
    (u := planeWave k d) (fun z _ => (twice (Finish.plane_regular k hd z)).contDiffWithinAt)
    (fun z _ => (Finish.plane_regular k hd z).pde)
    (show t • d ∈ exterior A.config by rw [A.exteriorConfig]; exact hc _ hy.le)
  filter_upwards [econt.continuousAt.eventually (lt_mem_nhds hy),
    econt.continuousAt.eventually (lt_mem_nhds hb)] with x he hf
  change planeWave k d x = Finish.total D d x
  rw [Finish.exterior_eq D d (hc x he.le)]
  exact (add_eq_left.mpr (h _ hf)).symm

theorem sensor_exists (R : Radial n k) (hn : 2 ≤ n) (hk : 0 < k)
    (hd : dot d d = 1) (hA : A.config.balls ≠ []) :
    ∃ (b : ℝ) (F : StrongDual ℂ (Window n b)),
      Sensor R (lift A hn hk (A.input k d)).f b F := by
  obtain ⟨t,ht⟩ := farCriterion.mp A.eventuallyZone
  let a := |t|+1
  let b := a+1
  have ha : 0 < a := by unfold a; positivity
  have hab : a < b := lt_add_one _
  have hta : t < a := (le_abs_self t).trans_lt (lt_add_one _)
  let W := lift A hn hk (A.input k d)
  have hw : ∀ x, t < euclidean x → Regular k W.f x := fun x h => W.smooth x (ht x h.le)
  have hs : ShellSmooth a b W.f := fun x h => twice (hw x (hta.trans_le h.1))
  obtain ⟨G,hG⟩ := test_extension hn hk ha hab hs
  let F : StrongDual ℂ (Window n b) := (mass n : ℂ)⁻¹ • G
  have hg (y) (hy : b+1 < euclidean y) :=
    outside_screen R hn hk ha hab hta hw W.out hy
  refine ⟨b,F,ha.trans hab,?_,?_⟩
  · by_contra! h
    have hplane (z : Point n) (hz : dot z z = 1) : L a b W.f (planeWave k z) = 0 := by
      have he : (mass n : ℂ)⁻¹ * G (plane k b z) = 0 := h _ hz
      rw [hG (planeWave k z) (fun x _ => Finish.plane_regular k hz x) (plane k b z) (phase_law k b z)] at he
      exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero (mass_ne hn))
    obtain ⟨y,hy,hne⟩ := never_quiet hn hk hd hA (b+1)
    apply hne
    exact (mul_eq_zero.mp ((hg y hy).symm.trans
      (plane_to_pole R hn hk ha hab hs hplane ((lt_add_one _).trans hy)))).resolve_left (mass_ne hn)
  · intro y hy v hv
    change (mass n : ℂ)⁻¹ * G v = _
    rw [hG (pole R y) (fun x hx => pole_regular_on R (hx.trans hy)) v hv,hg _ hy,
      inv_mul_cancel_left₀ (mass_ne hn)]
end Size
end Passive
end
