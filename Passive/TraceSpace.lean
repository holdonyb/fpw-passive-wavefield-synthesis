import Passive.SelfKernel

/-! Traces of outgoing fields and their integral parametrices. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

def traces (A : Rig n) (k : ℝ) : Submodule ℂ A.Input where
  carrier := {g | ∃ F : Beam A k, F.edge = g}
  zero_mem' := ⟨⟨fun _ => 0,0,fun _ _ => zeroReg,fun _ _ => tendsto_const_nhds,zeroRad⟩,rfl⟩
  add_mem' := by
    rintro _ _ ⟨U,rfl⟩ ⟨V,rfl⟩
    exact ⟨⟨fun y => U.f y + V.f y,U.edge + V.edge,
      fun _ h => (U.smooth _ h).add (V.smooth _ h),
      fun i v => (U.trace i v).add (V.trace i v),U.out.add V.out⟩,rfl⟩
  smul_mem' := by
    rintro a _ ⟨U,rfl⟩
    exact ⟨⟨fun y => a * U.f y,a • U.edge,
      fun _ h => (U.smooth _ h).mul a,
      fun i v => (U.trace i v).const_mul a,
      ⟨U.out.smooth.mono (fun _ h => h.mul a),
        Emits.mul (x := id) (F := fun _ => U.f) U.out.limit U.out.smooth a⟩⟩,rfl⟩

variable (R : Radial n k) (A : Rig n)

def crossKernel {i j : A.J} (h : i ≠ j) : Kernel n :=
  ⟨fun p => free R (A.b j) p.2.val (rim (A.b i) p.1.val),by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (freeSmooth R (A.outsideRim h p.1) p.2).continuousAt.comp
      (f := fun q : Sph n × Sph n => (rim (A.b i) q.1.val,q.2.val))
      (by unfold rim; fun_prop)⟩

open Classical in
def correction (hn : 2 ≤ n) (i j : A.J) (f : Density n) : Density n :=
  if h : i = j then selfPart hn R (A.b j) f
  else applyK (data hn) (crossKernel R A h) f

lemma correction_paired (hn : 2 ≤ n) (hk : 0 < k) (i j : A.J) :
    Paired (dual (data hn)) (correction R A hn i j) := by
  by_cases h : i = j
  · have he : correction R A hn i j = selfPart hn R (A.b j) := by
      ext f v
      simp [correction,h]
    rw [he]
    exact self_paired hn hk R _
  · have he : correction R A hn i j = applyK (data hn) (crossKernel R A h) := by
      ext f v
      simp [correction,h]
    rw [he]
    exact applyK_paired _ _

def edgeMap (hn : 2 ≤ n) (f : A.Input) : A.Input :=
  fun i => ∑ j, correction R A hn i j (f j)

lemma edgeMap_paired (hn : 2 ≤ n) (hk : 0 < k) :
    Paired (listPair (dual (data hn))) (edgeMap R A hn) :=
  Paired.matrix _ (dual_add _) (dual_add_right _) (correction_paired R A hn hk)

lemma edgeMap_mem (hn : 2 ≤ n) (hk : 0 < k) (f : A.Input) :
    f + edgeMap R A hn f ∈ traces A k := by
  classical
  let S := data hn
  let U := fun j => avg S (f j) (surface R (A.b j))
  refine ⟨⟨fun y => ∑ j, U j y,f + edgeMap R A hn f,
    fun x hx => Regular.sum _ (fun j _ => avgReg S _ R _ (hx j)),?_,
    Radiates.sum _ (fun _ _ => avgRadiates R S _ _)⟩,rfl⟩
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
end Boundary
end Passive
end
