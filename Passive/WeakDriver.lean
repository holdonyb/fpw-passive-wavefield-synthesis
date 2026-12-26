import Passive.PhysRig
import Passive.Trace

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

structure Estimates (R : Radial n k) (S : SphereData n) (d : Point n) : Prop where
  bound :
    ∃ a₀ M : ℝ, 0 < a₀ ∧ 0 < M ∧
      ∀ b : Ball n, b.radius < a₀ → ∀ x : Point n, M ≤ euclidean (x-b.center) →
        ∀ φ ψ : Density n, ‖avg S φ (surface R b) x - avg S ψ (surface R b) x‖ ≤
          ((‖R.c‖ + 1) * cap n b.radius / euclidean (x-b.center) ^ spread n) * ‖φ-ψ‖
  focus_bound : ∀ {B η : ℝ}, 0 < B → 0 < η →
    ∃ a₀ M : ℝ, 0 < a₀ ∧ 0 < M ∧
      ∀ b : Ball n, b.radius < a₀ → M ≤ euclidean b.center →
        ∀ W : ℝ, 0 < W → W ≤ 2 * euclidean b.center →
        ∀ x : Point n, euclidean x ≤ B →
         ‖((W ^ spread n : ℝ) : ℂ) * avg S (drive k d b) (surface R b) x +
             (cap n b.radius : ℂ) * R.c * focus k d W b.center x‖ ≤ cap n b.radius * η

namespace WeakLayer

variable (R : Radial n k) (S : SphereData n) (A : Rig n)

/-- The single-ball kernel bound needed on average fields. -/
def major (b : Ball n) (x : Point n) : ℝ :=
  (‖R.c‖ + 1) * cap n b.radius / euclidean (x-b.center) ^ spread n

def Control (M : ℝ) (b : Ball n) : Prop := ∀ x : Point n, M ≤ euclidean (x-b.center) →
  ∀ φ ψ : Density n, ‖avg S φ (surface R b) x - avg S ψ (surface R b) x‖ ≤
    major R b x * ‖φ-ψ‖

def field (v : A.Input) (x : Point n) : ℂ :=
  ∑ j, avg S (v j) (surface R (A.b j)) x

def neighbor (v : A.Input) (i j : A.J) : Density n := by
  classical
  exact if h : i = j then 0 else
    ⟨fun u => avg S (v j) (surface R (A.b j)) (rim (A.b i) u.val),
     continuous_iff_continuousAt.mpr fun u =>
       (avgReg S (v j) R (A.b j) (A.outsideRim h u)).smooth.continuousAt.comp
        (f := fun u : Sph n => rim (A.b i) u.val)
        ((rimCont _).comp continuous_subtype_val).continuousAt⟩

def edge (v : A.Input) : A.Input :=
  fun i => imprint R S (A.b i) (v i) + ∑ j, neighbor R S A v i j

theorem neighbor_self (v : A.Input) (i : A.J) : neighbor R S A v i i = 0 := by
  simp [neighbor]

theorem neighbor_other (v : A.Input) {i j : A.J} (h : i ≠ j) (u : Sph n) :
    neighbor R S A v i j u =
      avg S (v j) (surface R (A.b j)) (rim (A.b i) u.val) := by
  simp [neighbor, h]

theorem field_zero (x : Point n) : field R S A 0 x = 0 := by simp [field,avg]

theorem edge_zero : edge R S A 0 = 0 := by
  funext i
  have hz (j : A.J) : neighbor R S A 0 i j = 0 := by
    by_cases h : i = j
    · subst j
      exact neighbor_self _ _ _ _ _
    · ext u : 1
      rw [neighbor_other _ _ _ _ h]
      simp [avg]
  simp [edge,imprint_zero,hz]

theorem field_limit (hn : 2 ≤ n) (hf : ∀ i, n = 2 → R.f (A.b i).radius ≠ 0)
    (v : A.Input) (i : A.J) (u : Sph n) :
    Tendsto (field R S A v) (𝓝[A.zone] (rim (A.b i) u.val)) (𝓝 (edge R S A v i u)) := by
  classical
  let a (j : A.J) := (if i = j then imprint R S (A.b i) (v i) u else 0) +
    neighbor R S A v i j u
  have hterm (j : A.J) (_ : j ∈ Finset.univ) :
      Tendsto (avg S (v j) (surface R (A.b j))) (𝓝[A.zone] (rim (A.b i) u.val)) (𝓝 (a j)) := by
    by_cases h : i = j
    · subst j
      simp only [a, if_true, neighbor_self, ContinuousMap.zero_apply, add_zero]
      exact (imprint_limit hn R S _ (hf i) (v i) u).mono_left
        (nhdsWithin_mono _ fun _ hx => hx i)
    · simp only [a, if_neg h, zero_add, neighbor_other R S A v h u]
      exact (avgReg S (v j) R _ (A.outsideRim h u)).smooth.continuousAt.continuousWithinAt
  have ha : ∑ j, a j = edge R S A v i u := by
    simp [a, Finset.sum_add_distrib, edge, ContinuousMap.sum_apply]
  rw [← ha]
  exact tendsto_finsetSum Finset.univ hterm

def beam (hn : 2 ≤ n) (hf : ∀ i, n = 2 → R.f (A.b i).radius ≠ 0)
    (v : A.Input) : Beam A k where
  f := field R S A v
  edge := edge R S A v
  smooth := fun _ hx => Regular.sum (F := fun i => avg S (v i) (surface R (A.b i)))
    Finset.univ (fun i _ => avgReg S _ R _ (hx i))
  trace := field_limit R S A hn hf v
  out := Radiates.sum (F := fun i => avg S (v i) (surface R (A.b i)))
    Finset.univ (fun i _ => avgRadiates R S (v i) (A.b i))

theorem major_nonneg (hn : 2 ≤ n) {b : Ball n} (hb : b.radius < 1) (x : Point n) :
    0 ≤ major R b x :=
  div_nonneg (mul_nonneg (by positivity) (capPos hn b.radius_pos hb).le)
    (Real.rpow_nonneg (enn _) _)

theorem far_dist (y : Point n) :
    Tendsto (fun x : Point n => euclidean (x-y)) (infinityE n) atTop :=
  farSub (x := id) (z := fun _ => y) (B := euclidean y) goFar
    (Eventually.of_forall fun _ => le_rfl)

theorem major_lim (hn : 2 ≤ n) (b : Ball n) :
    Tendsto (major R b) (infinityE n) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (spreadPos hn)).comp (far_dist b.center))

theorem at_index {M : ℝ} (hn : 2 ≤ n) (hc : ∀ i, Control R S M (A.b i))
    (ht : ∀ i, (A.b i).radius < 1) (x : Point n) (i : A.J)
    (hx : M ≤ euclidean (x-(A.b i).center)) (v w : A.Input) :
    ‖avg S (v i) (surface R (A.b i)) x - avg S (w i) (surface R (A.b i)) x‖ ≤
      major R (A.b i) x * ‖v-w‖ := by
  refine (hc i x hx _ _).trans (mul_le_mul_of_nonneg_left ?_ (major_nonneg R hn (ht i) x))
  exact norm_le_pi_norm (v-w) i

theorem field_bound {M : ℝ} (hn : 2 ≤ n) (hc : ∀ i, Control R S M (A.b i))
    (ht : ∀ i, (A.b i).radius < 1)
    (x : Point n) (hx : ∀ i, M ≤ euclidean (x-(A.b i).center)) (v w : A.Input) :
    ‖field R S A v x - field R S A w x‖ ≤
      (∑ i, major R (A.b i) x) * ‖v-w‖ := by
  unfold field
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum
    fun i _ => at_index R S A hn hc ht x i (hx i) v w)

theorem field_tail {M : ℝ} (hn : 2 ≤ n) (hc : ∀ i, Control R S M (A.b i))
    (ht : ∀ i, (A.b i).radius < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ x, B ≤ euclidean x → ∀ v w, ‖field R S A v x - field R S A w x‖ ≤
      δ * ‖v-w‖ := by
  have hfar : ∀ᶠ x in infinityE n, ∀ i, M ≤ euclidean (x-(A.b i).center) :=
    eventually_all.mpr fun i => (far_dist _).eventually (eventually_ge_atTop M)
  have hlim : Tendsto (fun x => ∑ i, major R (A.b i) x) (infinityE n) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (f := fun i => major R (A.b i)) (a := fun _ => 0)
        Finset.univ (fun i _ => major_lim R hn (A.b i))
  apply farCriterion.mp
  filter_upwards [hfar, hlim.eventually_lt_const hδ] with x hx h v w
  exact (field_bound R S A hn hc ht x hx v w).trans
    (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))

def driver {M : ℝ} (hn : 2 ≤ n) (hf : ∀ i, n = 2 → R.f (A.b i).radius ≠ 0)
    (hc : ∀ i, Control R S M (A.b i)) (ht : ∀ i, (A.b i).radius < 1) : Driver A k where
  lift := beam R S A hn hf
  zero := fun x _ => field_zero R S A x
  zeroEdge := edge_zero R S A
  tail := field_tail R S A hn hc ht

end WeakLayer
end Layer
end Physical
end Passive
end
