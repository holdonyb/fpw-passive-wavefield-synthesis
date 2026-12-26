import Passive.MirrorValue
import Passive.Rellich

/-! A layer annihilating the traces also vanishes in the exterior. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

variable {A : Rig n} {u : Point n → ℂ}

lemma vanish_at (hn : 2 ≤ n) (hk : 0 < k)
    (hu : ∀ x ∈ A.zone, Regular k u x) (hs : Radiates k u)
    (ht : ∀ i v, Tendsto u (𝓝[A.zone] (rim (A.b i) (v : Sph n).val)) (𝓝 0)) :
    ∀ x ∈ A.zone, u x = 0 := by
  let w := A.zone.indicator u
  have ha (x : Point n) (hx : x ∈ A.zone) : w =ᶠ[𝓝 x] u := by
    filter_upwards [A.zoneOpen.mem_nhds hx] with y hy using indicator_of_mem hy _
  have hr (x : Point n) (hx : x ∈ A.zone) : Regular k w x :=
    (hu x hx).congr (ha x hx)
  have hout : Radiates k w := by
    refine ⟨A.eventuallyZone.mono hr, hs.limit.congr' ?_⟩
    filter_upwards [A.eventuallyZone] with x hx
    have h := ha x hx
    rw [rad,rad,D,D,h.eq_of_nhds,h.fderiv_eq]
  have hz : SoundSoft A.config w := by
    intro b hb x hx
    obtain ⟨i,rfl⟩ := A.memConfig.mp hb
    have hnot : x ∉ A.zone := fun h => (h i).ne hx.symm
    have hw : w x = 0 := indicator_of_notMem hnot _
    refine ⟨hw,?_⟩
    rw [A.exteriorConfig]
    change Tendsto w (𝓝[A.zone] x) (𝓝 (w x))
    rw [hw]
    obtain ⟨v,rfl⟩ := Finish.boundary_rim hx
    apply (ht i v).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy using (indicator_of_mem hy u).symm
  have hw : Set.EqOn w (fun _ => 0) (exterior A.config) :=
    Conservation.exterior_vanish hn hk
      (by rw [A.exteriorConfig]; exact Finish.smooth_of_regular hr 2)
      (by rw [A.exteriorConfig]; exact fun x hx => (hr x hx).pde)
      hout.sommerfeld hz
  rw [A.exteriorConfig] at hw
  exact fun x hx => ((ha x hx).eq_of_nhds).symm.trans (hw hx)

variable (R : Radial n k) (S : SphereData n) (A : Rig n) (g : A.Input)

open Classical in
def rest (i : A.J) (x : Point n) :=
  ∑ j ∈ Finset.univ.erase i, single R S (A.b j) (g j) x

lemma rest_eq (i : A.J) (x : Point n) :
    field R S A g x = single R S (A.b i) (g i) x + rest R S A g i x := by
  classical
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm

lemma rest_reg (i : A.J) (v : Sph n) :
    Regular k (rest R S A g i) (rim (A.b i) v.val) := by
  classical
  exact Regular.sum _ fun j hj => single_reg R S _ _
    (outer_away _ (A.outsideRim (Ne.symm (Finset.mem_erase.mp hj).1) v))

lemma field_zero (hn : 2 ≤ n) (hk : 0 < k)
    (h : ∀ q ∈ traces A k, listPair (dual (data hn)) q g = 0) :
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
    have he := interior_zero R (data hn) A h (i := i) (reflect_inside b hx)
    rw [rest_eq _ _ _ _ i] at he
    unfold w W
    rw [rest_eq _ _ _ _ i,sub_add_sub_comm,he,sub_zero]
  have ht := hf.comp ((TraceAux.coord_lim b v).mono_left
    (nhdsWithin_mono _ (show A.zone ⊆ outside b from fun _ hz => hz i)))
  simpa only [Function.comp_def,rim_coord] using ht
end Boundary
end Passive
end
