import Passive.SensorCloud

/-! The sum of exact single-obstacle solutions with an explicit cross-interaction trace. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Size
open Physical Physical.Layer
open Cavity Conservation Conservation.Outer Boundary Sharp Closure Equal
variable {n : ℕ} {k : ℝ}
variable (hn : 2 ≤ n) (hk : 0 < k) (A : Rig n)

def solo (p : Ball n) (φ : Density n) := lift (singleBall p) hn hk (fun _ => φ)

def field (v : A.Input) (x : Point n) : ℂ := ∑ i, (solo hn hk (A.b i) (v i)).f x

def interaction (v : A.Input) (i j : A.J) : Density n := by
  classical
  exact if h : i = j then 0 else
    ⟨fun u => (solo hn hk (A.b j) (v j)).f (rim (A.b i) u.val),
      continuous_iff_continuousAt.mpr fun u =>
        ((solo hn hk (A.b j) (v j)).smooth _ (fun _ => A.outsideRim h u)).smooth.continuousAt.comp
          (f := fun u : Sph n => rim (A.b i) u.val)
          ((rimCont _).comp continuous_subtype_val).continuousAt⟩

def margin (v : A.Input) : A.Input := fun i => v i + ∑ j, interaction hn hk A v i j

lemma interaction_zero (v : A.Input) (i : A.J) : interaction hn hk A v i i = 0 := by
  simp [interaction]

lemma interaction_other (v : A.Input) {i j : A.J} (h : i ≠ j) (u : Sph n) :
    interaction hn hk A v i j u = (solo hn hk (A.b j) (v j)).f (rim (A.b i) u.val) := by
  simp [interaction,h]

lemma margin_zero : margin hn hk A 0 = 0 := by
  funext i
  have hz (j : A.J) : interaction hn hk A 0 i j = 0 := by
    by_cases h : i = j
    · subst j
      exact interaction_zero _ _ _ _ _
    · ext u : 1
      rw [interaction_other _ _ _ _ h]
      exact response_zero _ _ _ _ (fun _ => A.outsideRim h u)
  simp [margin,hz]

lemma field_trace (v : A.Input) (i : A.J) (u : Sph n) :
    Tendsto (field hn hk A v) (𝓝[A.zone] (rim (A.b i) u.val)) (𝓝 (margin hn hk A v i u)) := by
  classical
  let a (j : A.J) := (if i = j then v i u else 0) + interaction hn hk A v i j u
  have hterm (j : A.J) (_ : j ∈ Finset.univ) :
      Tendsto (solo hn hk (A.b j) (v j)).f (𝓝[A.zone] (rim (A.b i) u.val)) (𝓝 (a j)) := by
    by_cases h : i = j
    · subst j
      simp only [a,if_true,interaction_zero,ContinuousMap.zero_apply,add_zero]
      have ht := (solo hn hk (A.b i) (v i)).trace () u
      unfold solo at ht
      rw [lift_edge] at ht
      exact ht.mono_left (nhdsWithin_mono _ fun _ hx _ => hx i)
    · simp only [a,if_neg h,zero_add,interaction_other hn hk A v h u]
      exact ((solo hn hk (A.b j) (v j)).smooth _ (fun _ => A.outsideRim h u)).smooth.continuousAt.continuousWithinAt
  have ha : ∑ j, a j = margin hn hk A v i u := by
    simp [a, Finset.sum_add_distrib, margin, ContinuousMap.sum_apply]
  rw [← ha]
  exact tendsto_finsetSum Finset.univ hterm

def trial (v : A.Input) : Beam A k where
  f := field hn hk A v
  edge := margin hn hk A v
  smooth := fun x hx => Regular.sum (F := fun i => (solo hn hk (A.b i) (v i)).f)
    Finset.univ (fun i _ => (solo hn hk (A.b i) (v i)).smooth x (fun _ => hx i))
  trace := field_trace hn hk A v
  out := Radiates.sum (F := fun i => (solo hn hk (A.b i) (v i)).f)
    Finset.univ (fun i _ => (solo hn hk (A.b i) (v i)).out)
end Size
end Passive
end
