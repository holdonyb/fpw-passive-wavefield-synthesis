import Passive.MovingBalls

/-! Moving traces without boundary derivatives or fixed boundary spaces. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Move
open Physical Physical.Layer
open Cavity
variable {n : ℕ} {k : ℝ}

variable {X : Type} [TopologicalSpace X] {A : X → Rig n}
  {K : Set (Point n)} {ε : ℝ}

/-- Approximate a fixed outgoing lift on an exterior compact set. Match a
continuous extension of its trace on the varying spheres, up to the same
tolerance. No identification of the input spaces at different parameters. -/
def Movable (k : ℝ) (A : X → Rig n) : Prop :=
  ∀ t (W : Beam (A t) k) (φ : Point n → ℂ),
    (∀ i (v : Sph n), ContinuousAt φ (rim ((A t).b i) v.val)) →
    (∀ i (v : Sph n), W.edge i v = φ (rim ((A t).b i) v.val)) →
    ∀ J, IsCompact J → J ⊆ (A t).zone → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ s in 𝓝 t, J ⊆ (A s).zone ∧ ∃ V : Beam (A s) k,
        (∀ x ∈ J, ‖V.f x - W.f x‖ ≤ ε) ∧
        ∀ i (v : Sph n), ‖V.edge i v - φ (rim ((A s).b i) v.val)‖ ≤ ε

lemma on_compact {Y : Type} [TopologicalSpace Y] {S : Set Y} {t : X}
    {p : X → Y → Prop} (hS : IsCompact S)
    (h : ∀ y ∈ S, ∀ᶠ v : X × Y in 𝓝 (t,y), p v.1 v.2) :
    ∀ᶠ s in 𝓝 t, ∀ y ∈ S, p s y := by
  have hs : {t} ×ˢ S ⊆ interior {v : X × Y | p v.1 v.2} := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x = t at hx
    subst x
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨U,V,ho,_,hu,hv,he⟩ :=
    generalized_tube_lemma isCompact_singleton hS isOpen_interior hs
  filter_upwards [ho.mem_nhds (hu (mem_singleton _))] with s h' y hy
    using (interior_subset (s := {v : X × Y | p v.1 v.2})) (he (show (s,y) ∈ U ×ˢ V from ⟨h',hv hy⟩))

lemma close_pair {Y : Type} [TopologicalSpace Y] {f g : Y → ℂ}
    {p : Y} {c : ℂ} (hf : Tendsto f (𝓝 p) (𝓝 c)) (hg : Tendsto g (𝓝 p) (𝓝 c))
    (he : 0 < ε) : ∀ᶠ y in 𝓝 p, ‖f y - g y‖ ≤ ε := by
  have h := hf.sub hg
  rw [sub_self] at h
  filter_upwards [Metric.tendsto_nhds.mp h ε he] with y hy
  simpa only [dist_zero_right] using hy.le

theorem shift_movable (hn : 2 ≤ n) (hk : 0 < k) (D : Rig n) {z : X → Point n}
    (hz : Continuous z) : Movable k (fun s => shift D (z s)) := by
  intro t W φ hc hw J hj hJ e he
  have ht : ∀ᶠ s in 𝓝 t, ∀ (i : D.J) (v : Sph n),
      ‖W.edge i v - φ (rim ((shift D (z s)).b i) v.val)‖ ≤ e := by
    apply eventually_all.mpr
    intro i
    suffices ∀ᶠ s in 𝓝 t, ∀ v ∈ (univ : Set (Sph n)),
        ‖W.edge i v - φ (rim ((shift D (z s)).b i) v.val)‖ ≤ e from
      this.mono fun _ h v => h v (mem_univ _)
    apply on_compact isCompact_univ
    intro v _
    have h₁ : Tendsto (fun p : X × Sph n => W.edge i p.2) (𝓝 (t,v))
        (𝓝 (φ (rim ((shift D (z t)).b i) v.val))) := by
      rw [← hw i v]
      exact ((W.edge i).continuous.comp continuous_snd).continuousAt
    refine close_pair h₁ ((hc i v).tendsto.comp ?_) he
    simp_rw [shift_rim]
    exact ((hz.comp continuous_fst).add ((rimCont _).comp
      (continuous_subtype_val.comp continuous_snd))).continuousAt
  let U := lift D hn hk W.edge
  have hf : ∀ᶠ s in 𝓝 t, ∀ x ∈ J, x ∈ (shift D (z s)).zone ∧
      ‖U.f (x-z s) - W.f x‖ ≤ e := by
    apply on_compact hj
    intro x hx
    have h := hJ hx
    have h' := (shift_zone _).mp h
    have hq : U.f (x-z t) = W.f x :=
      (shift_response hn hk _ _ h).symm.trans (lift_eq _ hn hk W rfl h)
    have hg : Tendsto (fun p : X × Point n => p.2-z p.1) (𝓝 (t,x)) (𝓝 (x-z t)) :=
      (continuous_snd.sub (hz.comp continuous_fst)).continuousAt
    have hu := ((U.smooth _ h').smooth.continuousAt.tendsto.comp hg)
    rw [hq] at hu
    have hv := (W.smooth _ h).smooth.continuousAt.tendsto.comp
      (continuous_snd.continuousAt (x := (t,x)))
    filter_upwards [hg.eventually (D.zoneOpen.eventually_mem h'),close_pair hu hv he] with p h₁ h₂
      using ⟨(shift_zone _).mpr h₁,h₂⟩
  filter_upwards [ht,hf] with s h₁ h₂
  refine ⟨fun _ hx => (h₂ _ hx).1,lift _ hn hk W.edge,fun x hx => ?_,?_⟩
  · rw [shift_response hn hk _ _ (h₂ x hx).1]
    exact (h₂ x hx).2
  rw [lift_edge]
  exact h₁

theorem Movable.uniform (hn : 2 ≤ n) (hk : 0 < k) (h : Movable k A)
    (P : ∀ t, Driver (A t) k) {B M : ℝ} (hM : 0 ≤ M)
    (he : ∀ t, (P t).Exact) (hc : ∀ t, (P t).Cost B M)
    (hr : ∀ t, (A t).Remote B) (d : Point n) (t : X) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ region n B,
      ‖Finish.total (P s) d x - Finish.total (P t) d x‖ < ε := by
  let η := (ε/2)/(M+1)
  have hη : 0 < η := by unfold η; positivity
  let W := Finish.response (P t) d
  have ht (i : (A t).J) (u : Sph n) :
      W.edge i u = -planeWave k d (rim ((A t).b i) u.val) := by
    unfold W Finish.response
    rw [he]
    rfl
  have hv := h t W (fun x => -planeWave k d x)
    (fun _ _ => (planeWave_contDiff _ _).continuous.neg.continuousAt) ht
    _ (regcompact n B) ((A t).controls (hr t)) _ hη
  filter_upwards [hv] with s hs x hx
  obtain ⟨hz,V,hf,hg⟩ := hs
  have hδ : ‖(A s).input k d - V.edge‖ ≤ η := by
    rw [norm_sub_rev]
    exact (A s).inputBound hη.le hg
  have hh := Boundary.trace_unique (A s) hn hk ((P s).lift V.edge) V (he s _) (hz hx)
  rw [Finish.exterior_eq _ _ (hz hx),Finish.exterior_eq _ _ ((A t).controls (hr t) hx),
    add_sub_add_left_eq_sub]
  apply lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (V.f x) _)
  rw [← hh]
  apply lt_of_le_of_lt (add_le_add ((hc s x hx _ _).trans (mul_le_mul_of_nonneg_left hδ hM))
    (show ‖((P s).lift V.edge).f x - W.f x‖ ≤ η by rw [hh]; exact hf x hx))
  rw [← add_one_mul,show (M+1)*η = ε/2 from mul_div_cancel₀ _ (by positivity)]
  exact half_lt_self hε
end Move
end Passive
end
