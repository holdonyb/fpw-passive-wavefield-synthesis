import Passive.TestExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Normed.Module.Connected

/-! Nonvanishing on a dense set of directions via a Banach-valued analytic exponential. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Size
open Physical Physical.Layer
open Cavity Conservation Conservation.Outer Boundary Sharp Closure Equal
variable {n : ℕ} {k : ℝ}
variable {a b : ℝ} {u : Point n → ℂ} {x y v : Point n}

def phaseMap (k b : ℝ) (v : Point n) : Window n b :=
  ⟨fun z => I * k * (dot v z.val : ℂ),by
    apply continuous_const.mul
    apply Complex.continuous_ofReal.comp
    unfold dot
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)⟩

lemma phase_law (k b : ℝ) (v : Point n) (z : region n (b+1)) :
    NormedSpace.exp (phaseMap k b v) z = planeWave k v z.val := by
  have hc : Continuous ⇑(ContinuousMap.evalAlgHom ℂ ℂ z) :=
    continuous_eval_const z
  rw [planeWave,Complex.exp_eq_exp_ℂ,← mul_assoc]
  exact NormedSpace.map_exp _ hc (phaseMap k b v)

def phaseLin (n : ℕ) (k b : ℝ) : Point n →L[ℝ] Window n b :=
  LinearMap.toContinuousLinearMap {
    toFun := phaseMap k b
    map_add' := by
      intro v w
      ext z
      change I * k * (dot (v+w) z.val : ℂ) = I * k * (dot v z.val : ℂ) + I * k * (dot w z.val : ℂ)
      rw [Beam.dot_add,Complex.ofReal_add,mul_add]
    map_smul' := by
      intro s v
      ext z
      change I * k * (dot (s • v) z.val : ℂ) = s • (I * k * (dot v z.val : ℂ))
      rw [Runge.dot_smul,Complex.ofReal_mul,Complex.real_smul]
      ring
  }

def plane (k b : ℝ) (v : Point n) : Window n b := NormedSpace.exp (phaseMap k b v)

lemma plane_analytic (k b : ℝ) (v : Point n) : AnalyticAt ℝ (plane k b) v :=
  (NormedSpace.exp_analytic _).comp ((phaseLin n k b).analyticAt v)

lemma euclidean_analytic (hx : x ≠ 0) : AnalyticAt ℝ euclidean x := by
  have h (i : Fin n) : AnalyticAt ℝ (fun z : Point n => z i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).analyticAt _
  have hdot : AnalyticAt ℝ (fun z : Point n => dot z z) x :=
    Finset.analyticAt_fun_sum (f := fun i (z : Point n) => z i * z i)
      Finset.univ (fun i _ => (h i).mul (h i))
  have hp : 0 < dot x x := (sq_pos_of_pos (epos hx)).trans_eq (euclidean_sq _)
  have h' : AnalyticAt ℝ (fun z => Real.exp (Real.log (dot z z) * (1/2))) x :=
    (((analyticAt_log hp).comp (f := fun z : Point n => dot z z) hdot).mul analyticAt_const).rexp
  apply h'.congr
  filter_upwards [hdot.continuousAt.eventually (lt_mem_nhds hp)] with z hz
  rw [euclidean,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hz]

lemma ray_analytic (hx : x ≠ 0) : AnalyticAt ℝ ray x :=
  ((euclidean_analytic hx).inv (epos hx).ne').smul analyticAt_id

lemma norm_ray (hx : x ≠ 0) : dot (ray x) (ray x) = 1 := by
  have hh := (epos hx).ne'
  rw [ray,Runge.dot_smul,Beam.dot_smul_right,← euclidean_sq]
  field_simp

lemma multiplier_analytic (k : ℝ) (F : StrongDual ℂ (Window n b)) :
    AnalyticOnNhd ℝ (fun z => F (plane k b (ray z))) ({0}ᶜ : Set (Point n)) :=
  fun _ hz => ((F.restrictScalars ℝ).analyticAt _).comp
    ((plane_analytic _ _ _).comp (ray_analytic hz))

lemma ray_unit (hv : dot v v = 1) : ray v = v := by
  rw [ray,Beam.eunit hv,inv_one,one_smul]

theorem near_nonzero (hn : 2 ≤ n) (F : StrongDual ℂ (Window n b))
    (hex : ∃ z, dot z z = 1 ∧ F (plane k b z) ≠ 0)
    (hv : dot v v = 1) {p : Point n → Prop} (hp : ∀ᶠ y in 𝓝 v, p y) :
    ∃ w, dot w w = 1 ∧ F (plane k b (-w)) ≠ 0 ∧ p w := by
  have hv' := negative_unit hv
  have hx : -v ≠ 0 := Beam.unit_ne hv'
  have ht : Tendsto (fun z => -ray z) (𝓝 (-v)) (𝓝 v) := by
    simpa only [ray_unit hv',neg_neg] using (ray_analytic hx).continuousAt.tendsto.neg
  by_contra! h
  have he : (fun z => F (plane k b (ray z))) =ᶠ[𝓝 (-v)] fun _ => 0 := by
    filter_upwards [ht.eventually hp,isOpen_ne.eventually_mem hx] with z hz h0
    by_contra hne
    exact h (-ray z) (negative_unit (norm_ray h0)) (by simpa using hne) hz
  have hr : 1 < Module.rank ℝ (Point n) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    change 1 < Module.finrank ℝ (Fin n → ℝ)
    rwa [Module.finrank_fin_fun]
  have hc := ((countable_singleton (0 : Point n)).isPathConnected_compl_of_one_lt_rank hr).isConnected
  obtain ⟨z,hz,hnz⟩ := hex
  have hh := (multiplier_analytic k F).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hc.isPreconnected hx he (show z ∈ ({0}ᶜ : Set (Point n)) from Beam.unit_ne hz)
  exact hnz (by simpa only [ray_unit hz] using hh)
end Size
end Passive
end
