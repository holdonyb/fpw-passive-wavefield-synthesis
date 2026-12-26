import Passive.RapidFields

/-! Continuity of exterior point evaluation via the algebraic dual parametrix. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Cavity
open Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

/-- Testing an algebraic functional on a single layer sum suffices for continuity.
The approximation need not have a linear remainder. -/
theorem lift_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {p : E → E → ℂ} {T : E → E} (hp : ∀ z, ∃ C : ℝ, ∀ x, ‖p x z‖ ≤ C * ‖x‖)
    (hT : Paired p T) (h0 : T 0 = 0) (L : E →ₗ[ℂ] ℂ)
    (hL : ∃ B : ℝ, ∀ x, ‖L (x + T x)‖ ≤ B * ‖x‖) :
    ∃ M : ℝ, ∀ y, ‖L y‖ ≤ M * ‖y‖ := by
  obtain ⟨B,hB⟩ := hL
  obtain ⟨V,_,hv,_,_,ha⟩ := hT (1/2) (by norm_num)
  obtain ⟨z,hz⟩ := ha L
  obtain ⟨C,hC⟩ := hp z
  refine ⟨(|B|+|C|)*2,fun y => ?_⟩
  obtain ⟨x,hx⟩ := shift_onto hv (y + V 0)
  have he : y = x + (V x - V 0) := by rw [←add_sub_assoc,hx,add_sub_cancel_right]
  have hn : ‖x‖ ≤ 2 * ‖y‖ := by
    have h := hv x 0
    rw [sub_zero] at h
    have hg := norm_sub_le y (V x - V 0)
    rw [he,add_sub_cancel_right] at hg
    rw [he]
    linarith
  have h0' : L (V 0) = 0 := by
    have hz' := hz 0
    rw [h0,zero_sub,map_neg] at hz'
    have he' := hC 0
    rw [←hz',norm_neg,norm_zero,mul_zero] at he'
    exact norm_le_zero_iff.mp he'
  have hr : L y = L (x + T x) - p x z := by
    rw [he,←hz x,map_add,map_add,map_sub,map_sub,h0']
    abel
  calc
    _ = ‖L (x + T x) - p x z‖ := by rw [hr]
    _ ≤ B * ‖x‖ + C * ‖x‖ := (norm_sub_le _ _).trans (add_le_add (hB x) (hC x))
    _ ≤ (|B|+|C|)*2*‖y‖ := by
      rw [←add_mul,mul_assoc (|B|+|C|)]
      exact mul_le_mul (add_le_add (le_abs_self _) (le_abs_self _)) hn (norm_nonneg _) (by positivity)

variable (A : Rig n) (hn : 2 ≤ n) (hk : 0 < k)

def lift (g : A.Input) : Beam A k := (solve_rapid A hn hk g).choose

lemma lift_edge (g : A.Input) : (lift A hn hk g).edge = g :=
  (solve_rapid A hn hk g).choose_spec.1

lemma lift_fast (g : A.Input) : Fast (lift A hn hk g).f :=
  (solve_rapid A hn hk g).choose_spec.2

lemma lift_eq (U : Beam A k) {g : A.Input} (hU : U.edge = g)
    {x : Point n} (hx : x ∈ A.zone) : (lift A hn hk g).f x = U.f x :=
  trace_unique A hn hk _ U ((lift_edge A hn hk g).trans hU.symm) hx

def evaluation (x : A.zone) : A.Input →ₗ[ℂ] ℂ where
  toFun g := (lift A hn hk g).f x
  map_add' g h := by
    let U := lift A hn hk g
    let V := lift A hn hk h
    let Z : Beam A k := ⟨fun y => U.f y + V.f y,U.edge + V.edge,
      fun _ hy => (U.smooth _ hy).add (V.smooth _ hy),
      fun i v => (U.trace i v).add (V.trace i v),U.out.add V.out⟩
    exact lift_eq A hn hk Z
      (congrArg₂ (· + ·) (lift_edge _ _ _ g) (lift_edge _ _ _ h)) x.property
  map_smul' a g := by
    let U := lift A hn hk g
    let Z : Beam A k := ⟨fun y => a * U.f y,a • U.edge,
      fun _ hy => (U.smooth _ hy).mul a,
      fun i v => (U.trace i v).const_mul a,
      ⟨U.out.smooth.mono (fun _ hy => hy.mul a),
        Emits.mul (x := id) (F := fun _ => U.f) U.out.limit U.out.smooth a⟩⟩
    exact lift_eq A hn hk Z (congrArg (a • ·) (lift_edge _ _ _ g)) x.property

lemma pairing_bound (S : SphereData n) (z : A.Input) :
    ∃ C : ℝ, ∀ x, ‖listPair (dual S) x z‖ ≤ C * ‖x‖ := by
  refine ⟨∑ i, ‖z i‖,fun x => ?_⟩
  unfold listPair
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_comm]
  exact (dual_bound S _ _).trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (norm_nonneg _))

lemma edge_zero (R : Radial n k) : edgeMap R A hn 0 = 0 := by
  classical
  funext i
  change (∑ j, correction R A hn i j 0) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : i = j
  · simp [correction,h,selfPart,imprint_zero]
  · ext x
    simp [correction,h,applyK_eval]

lemma frame_bound (R : Radial n k) (x : A.zone) :
    ∃ B : ℝ, ∀ g, ‖evaluation A hn hk x (g + edgeMap R A hn g)‖ ≤ B * ‖g‖ := by
  let S := data hn
  let F := fun i => surface R (A.b i)
  let Y := fun i => (⟨fun u : Sph n => F i (x.val,u.val),
    (surfaceFamily R (A.b i)).cont (x.property i)⟩ : Density n)
  refine ⟨∑ i, ‖Y i‖,fun g => ?_⟩
  have he := lift_eq A hn hk (frameBeam R A hn hk g) (g := g + edgeMap R A hn g) rfl x.property
  change ‖(lift A hn hk _).f _‖ ≤ _
  rw [he,Finset.sum_mul]
  change ‖∑ i, avg S (g i) (F i) x.val‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (avgBound S (g i) (F := F i) (x := x.val) (fun u => (Y i).norm_coe_le_norm u)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm g i) (norm_nonneg _))

theorem evaluation_bound (x : A.zone) : ∃ M : ℝ, ∀ g, ‖evaluation A hn hk x g‖ ≤ M * ‖g‖ :=
  let R := RadialKernel.build hn hk
  lift_bound (pairing_bound A _) (edgeMap_paired R A hn hk) (edge_zero A hn R) _
    (frame_bound A hn hk R x)

def evaluate (x : A.zone) : A.Input →L[ℂ] ℂ :=
  (evaluation A hn hk x).mkContinuousOfExistsBound (evaluation_bound A hn hk x)

lemma evaluate_apply (x : A.zone) (g : A.Input) :
    evaluate A hn hk x g = (lift A hn hk g).f x := rfl
end Cavity
end Passive
end
