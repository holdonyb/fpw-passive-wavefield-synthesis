import Passive.FarEnvelope

/-! Stability of the trace argument with the natural radial decay built into its domain. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Cavity
open Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

/-- The trace subspace obtained with the optimal spherical decay. -/
def rapid (A : Rig n) (k : ℝ) : Submodule ℂ A.Input where
  carrier := {g | ∃ F : Beam A k, F.edge = g ∧ Fast F.f}
  zero_mem' := ⟨⟨fun _ => 0,0,fun _ _ => zeroReg,fun _ _ => tendsto_const_nhds,zeroRad⟩,rfl,fast_zero⟩
  add_mem' := by
    rintro _ _ ⟨U,rfl,hu⟩ ⟨V,rfl,hv⟩
    exact ⟨⟨fun y => U.f y + V.f y,U.edge + V.edge,
      fun _ h => (U.smooth _ h).add (V.smooth _ h),
      fun i v => (U.trace i v).add (V.trace i v),U.out.add V.out⟩,rfl,hu.add hv⟩
  smul_mem' := by
    rintro a _ ⟨U,rfl,hu⟩
    exact ⟨⟨fun y => a * U.f y,a • U.edge,
      fun _ h => (U.smooth _ h).mul a,
      fun i v => (U.trace i v).const_mul a,
      ⟨U.out.smooth.mono (fun _ h => h.mul a),
        Emits.mul (x := id) (F := fun _ => U.f) U.out.limit U.out.smooth a⟩⟩,rfl,hu.mul a⟩

variable (R : Radial n k) (A : Rig n)

def frameBeam (hn : 2 ≤ n) (hk : 0 < k) (f : A.Input) :
    Beam A k := by
  classical
  let S := data hn
  let U := fun j => avg S (f j) (surface R (A.b j))
  refine ⟨fun y => ∑ j, U j y,f + edgeMap R A hn f,
    fun x hx => Regular.sum _ (fun j _ => avgReg S _ R _ (hx j)),?_,
    Radiates.sum _ (fun _ _ => avgRadiates R S _ _)⟩
  intro i v
  let V := fun j => (if j = i then f i v else 0) + correction R A hn i j (f j) v
  have hv : (f + edgeMap R A hn f) i v = ∑ j, V j := by
    simp [V,edgeMap,ContinuousMap.sum_apply,Finset.sum_add_distrib]
  rw [hv]
  apply tendsto_finsetSum
  intro j _
  by_cases hij : i = j
  · subst j
    have hv' : V i = imprint R S (A.b i) (f i) v := by
      simp [V,correction,selfPart,S]
    rw [hv']
    exact (imprint_limit hn R S _ (fun _ => never_zero R hn hk (A.b i).radius_pos) _ v).mono_left
      (nhdsWithin_mono _ (fun _ h => h i))
  · have hv' : V j = U j (rim (A.b i) v.val) := by
      simp only [V,if_neg (Ne.symm hij),zero_add,correction,dif_neg hij,applyK_eval]
      rfl
    rw [hv']
    exact (avgReg S _ R _ (A.outsideRim hij v)).smooth.continuousAt.continuousWithinAt

lemma rapid_edge (hn : 2 ≤ n) (hk : 0 < k) (f : A.Input) :
    f + edgeMap R A hn f ∈ rapid A k :=
  ⟨frameBeam R A hn hk f,rfl,Fast.sum Finset.univ (fun i _ => fast_avg R (data hn) (A.b i) (f i))⟩

lemma rapid_pole {i : A.J} {y : Point n} (hy : y ∈ inner (A.b i)) :
    ∃ q ∈ rapid A k, ∀ j u, q j u = pole R y (rim (A.b j) u.val) := by
  have hp (j : A.J) (u : Sph n) : 0 < euclidean (rim (A.b j) u.val - y) := by
    rw [ecomm]
    exact sep_pos (inner_away A hy j) u
  let q : A.Input := fun j => ⟨fun u => pole R y (rim (A.b j) u.val),by
    refine continuous_iff_continuousAt.mpr (fun u => ?_)
    exact (pole_smooth R (hp j u)).continuousAt.comp
      (f := fun v : Sph n => rim (A.b j) v.val) (by unfold rim; fun_prop)⟩
  have hr (x : Point n) (hx : x ∈ A.zone) : Regular k (pole R y) x := by
    have ne : x ≠ y := by
      rintro rfl
      exact (lt_asymm (show euclidean (x - (A.b i).center) < (A.b i).radius from hy) (hx i))
    exact pole_regular R (epos (sub_ne_zero.mpr ne))
  refine ⟨q,⟨⟨pole R y,q,hr,fun j u =>
    (pole_smooth R (hp j u)).continuousAt.continuousWithinAt,?_⟩,rfl,fast_pole R y⟩,fun _ _ => rfl⟩
  exact ⟨A.eventuallyZone.mono hr,emitsPole R (x := id) (z := fun _ => y)
    goFar (Eventually.of_forall fun _ => le_rfl)⟩

variable (S : SphereData n)

lemma rapid_inside {g : A.Input} (h : ∀ q ∈ rapid A k, listPair (dual S) q g = 0)
    {i : A.J} {y : Point n} (hy : y ∈ inner (A.b i)) :
    field R S A g y = 0 := by
  obtain ⟨q,hq,he⟩ := rapid_pole R A hy
  refine Eq.trans ?_ (h q hq)
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards with u
  simp only [smul_eq_mul,mono,he,pole,ecomm y (rim (A.b j) u.val),mul_comm]

lemma rapid_outside (g : A.Input) (hn : 2 ≤ n) (hk : 0 < k)
    (h : ∀ q ∈ rapid A k, listPair (dual (data hn)) q g = 0) :
    ∀ x ∈ A.zone, field R (data hn) A g x = 0 := by
  apply vanish_at hn hk (fun x hx => field_reg R (data hn) A g hx) (field_out R _ A g)
  intro i v
  let b := A.b i
  let w := field R (data hn) A g
  let W := rest R (data hn) A g i
  have hw : ContinuousAt W (rim b v.val) :=
    (rest_reg R (data hn) A g i v).smooth.continuousAt
  have hr : Tendsto (fun x => W (rim b x) - W (rim b (reflect x))) (spatial v) (𝓝 0) := by
    simpa only [sub_self,Function.comp_apply] using (hw.tendsto.comp (rim_lim b v)).sub
      (hw.tendsto.comp (reflect_lim b v))
  have hf : Tendsto (fun x => w (rim b x)) (spatial v) (𝓝 0) := by
    have ht := (mirror_limit R hn b (g i) v).add hr
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards [outside_event v] with x hx
    have he := rapid_inside R A (data hn) h (i := i) (reflect_inside b hx)
    rw [rest_eq _ _ _ _ i] at he
    unfold w W
    rw [rest_eq _ _ _ _ i,sub_add_sub_comm,he,sub_zero]
  have ht := hf.comp ((TraceAux.coord_lim b v).mono_left
    (nhdsWithin_mono _ (show A.zone ⊆ outside b from fun _ hz => hz i)))
  simpa only [Function.comp_def,rim_coord] using ht

include R in
lemma rapid_zero (hn : 2 ≤ n) (hk : 0 < k)
    (g : A.Input) (h : ∀ q ∈ rapid A k, listPair (dual (data hn)) q g = 0)
    (i : A.J) (v : Sph n) : g i v = 0 := by
  letI := spatial_ne v
  let W := rest R (data hn) A g i
  let u := single R (data hn) (A.b i) (g i)
  have ht : Tendsto (jump (A.b i) u) (spatial v) (𝓝 0) := by
    apply (smooth_jump (A.b i) (u := -W) v (rest_reg R (data hn) A g i v).smooth.neg).congr'
    filter_upwards [outside_event v,spatial_zone A i v] with x hx hz
    have hw (y : Point n) : u y + W y = field R (data hn) A g y := (rest_eq _ _ _ _ i y).symm
    have hi := reflect_inside (A.b i) hx
    symm
    unfold jump
    congr 1
    · congr 1
      apply slope_of_sum_zero
      filter_upwards [(inner_open _).mem_nhds hi] with y hy
      rw [hw,rapid_inside R A _ h (i := i) hy]
    apply slope_of_sum_zero
    filter_upwards [A.zoneOpen.mem_nhds hz] with y hy
    rw [hw,rapid_outside R A g hn hk h y hy]
  exact (mul_eq_zero.mp (tendsto_nhds_unique (jump_limit R (A.b i) (g i) hn v) ht)).resolve_left
    two_ne_zero

theorem rapid_surjective (hn : 2 ≤ n) (hk : 0 < k) :
    rapid A k = ⊤ := by
  let R := RadialKernel.build hn hk
  refine resolve (rapid A k) ?_ ?_ (edgeMap_paired R A hn hk) (rapid_edge R A hn hk) ?_
  · intro x y z
    simp only [listPair, Pi.add_apply, dual_add, Finset.sum_add_distrib]
  · intro x y z
    simp only [listPair, Pi.add_apply, dual_add_right, Finset.sum_add_distrib]
  · intro g h x
    simp [listPair,dual,rapid_zero R A hn hk g h]

theorem solve_rapid (hn : 2 ≤ n) (hk : 0 < k) (f : A.Input) :
    ∃ U : Beam A k, U.edge = f ∧ Fast U.f := by
  change f ∈ rapid A k
  rw [rapid_surjective A hn hk]
  exact Submodule.mem_top
end Cavity
end Passive
end
