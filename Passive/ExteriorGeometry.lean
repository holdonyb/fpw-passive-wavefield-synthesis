import Passive.LocalControl

/-! Preconnectedness after excising finitely many disjoint physical balls. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
namespace Continuation
variable {n : ℕ}

/-- In a preconnected set, remove a closed part with a preconnected outer collar. -/
lemma excise {X : Type*} [TopologicalSpace X] {S A V : Set X}
    (hs : IsPreconnected S) (ha : IsClosed A) (hv : IsOpen V)
    (hav : A ⊆ V) (hvs : V \ A ⊆ S) (hc : IsPreconnected (V \ A)) :
    IsPreconnected (S \ A) := by
  intro U W hu hw hcov hU hW
  have aux (u v : Set X) (h₁ : IsOpen u) (h₂ : IsOpen v) (ht : S \ A ⊆ u ∪ v)
      (hx : ((S \ A) ∩ u).Nonempty) (hy : ((S \ A) ∩ v).Nonempty)
      (hh : V \ A ⊆ u) : ((S \ A) ∩ (u ∩ v)).Nonempty := by
    have hcov' : S ⊆ (u ∪ V) ∪ (v \ A) := by
      intro x h
      by_cases h' : x ∈ A
      · exact Or.inl (Or.inr (hav h'))
      rcases ht ⟨h,h'⟩ with h₃ | h₃
      · exact Or.inl (Or.inl h₃)
      exact Or.inr ⟨h₃,h'⟩
    obtain ⟨x,⟨hxs,_⟩,hxu⟩ := hx
    obtain ⟨y,⟨hys,hya⟩,hyv⟩ := hy
    obtain ⟨z,hzs,hz,⟨hzv,hza⟩⟩ := hs _ _ (h₁.union hv) (h₂.sdiff ha)
      hcov' ⟨x,hxs,Or.inl hxu⟩ ⟨y,hys,hyv,hya⟩
    exact ⟨z,⟨hzs,hza⟩,hz.elim id (fun h => hh ⟨h,hza⟩),hzv⟩
  have ht : V \ A ⊆ U ∪ W := fun _ hx => hcov ⟨hvs hx,hx.2⟩
  by_cases h : (V \ A ∩ (U ∩ W)).Nonempty
  · obtain ⟨x,hx,h'⟩ := h
    exact ⟨x,⟨hvs hx,hx.2⟩,h'⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp hc U W hu hw ht
    (not_nonempty_iff_eq_empty.mp h) with h' | h'
  · exact aux U W hu hw hcov hU hW h'
  rw [inter_comm U W]
  exact aux W U hw hu (by rwa [union_comm]) hW hU h'

/-- The Euclidean annulus is a continuous image of a product using the
unit sphere in the ambient product norm. -/
lemma physical_annulus (hn : 2 ≤ n) (b : Ball n) (R : ℝ) :
    IsPreconnected ({x : Point n | euclidean (x - b.center) < R} \ b.carrier) := by
  have hrank : 1 < Module.rank ℝ (Point n) := by
    rw [← Module.finrank_eq_rank, Module.finrank_pi, Fintype.card_fin]
    exact_mod_cast (show 1 < n by omega)
  let T := Ioo b.radius R ×ˢ sphere (0 : Point n) 1
  let F : ℝ × Point n → Point n := fun p => p.1 • ray p.2 + b.center
  have ht : IsPreconnected T :=
    isPreconnected_Ioo.prod (isPreconnected_sphere hrank _ _)
  have hc : ContinuousOn F T := by
    refine (continuous_fst.continuousOn.smul ?_).add continuousOn_const
    rintro ⟨s,y⟩ ⟨_,hy⟩
    change y ∈ sphere (0 : Point n) 1 at hy
    rw [mem_sphere,dist_zero_right] at hy
    have h : 0 < euclidean y := lt_of_lt_of_le (by rw [hy]; norm_num) (norm_le_e y)
    exact ((Beam.ray_cont h).comp_of_eq continuousAt_snd rfl).continuousWithinAt
  have him : F '' T = {x : Point n | euclidean (x - b.center) < R} \ b.carrier := by
    ext x
    constructor
    · rintro ⟨⟨s,y⟩,⟨hs,hy⟩,rfl⟩
      change s ∈ Ioo b.radius R at hs
      change y ∈ sphere (0 : Point n) 1 at hy
      rw [mem_sphere,dist_zero_right] at hy
      have h : 0 < euclidean y := lt_of_lt_of_le (by rw [hy]; norm_num) (norm_le_e y)
      have hs' := b.radius_pos.trans hs.1
      simp only [F,Set.mem_sdiff,mem_setOf_eq,Ball.carrier,add_sub_cancel_right,escale,
        rayLen h,mul_one,abs_of_pos hs',not_le]
      exact ⟨hs.2,hs.1⟩
    · rintro ⟨hx,hx'⟩
      have hy : b.radius < euclidean (x - b.center) := lt_of_not_ge hx'
      have he := b.radius_pos.trans hy
      have h : 0 < ‖x - b.center‖ := norm_pos_iff.mpr (by
        intro hz
        rw [hz,ezero] at he
        exact (lt_irrefl _ he))
      refine ⟨(euclidean (x - b.center), ‖x - b.center‖⁻¹ • (x - b.center)),
        ⟨⟨hy,hx⟩,?_⟩,?_⟩
      · change ‖x - b.center‖⁻¹ • (x - b.center) ∈ sphere (0 : Point n) 1
        rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ h.ne']
      simp only [F,Beam.ray_scale (inv_pos.mpr h),rayMul he,sub_add_cancel]
  rw [← him]
  exact ht.image F hc

lemma excise_ball (hn : 2 ≤ n) {S : Set (Point n)} (hs : IsPreconnected S)
    (ho : IsOpen S) (b : Ball n) (hb : b.carrier ⊆ S) :
    IsPreconnected (S \ b.carrier) := by
  have hK : IsCompact b.carrier :=
    (Homeomorph.subRight b.center).isCompact_preimage.mpr (regcompact n b.radius)
  obtain ⟨δ,hδ,ht⟩ := hK.exists_cthickening_subset_open ho hb
  have hv : IsOpen {x : Point n | euclidean (x - b.center) < b.radius + δ} :=
    isOpen_lt (econt.comp (continuous_id.sub continuous_const)) continuous_const
  refine excise hs hK.isClosed hv (fun _ hx =>
    lt_of_le_of_lt (show _ ≤ b.radius from hx) (lt_add_of_pos_right _ hδ)) ?_
    (physical_annulus hn b _)
  rintro x ⟨hx,hx'⟩
  change euclidean (x - b.center) < b.radius + δ at hx
  have hy : b.radius < euclidean (x - b.center) := lt_of_not_ge hx'
  have he := b.radius_pos.trans hy
  let y := b.radius • ray (x - b.center) + b.center
  have hmem : y ∈ b.carrier := by
    change euclidean (y - b.center) ≤ b.radius
    rw [show y - b.center = b.radius • ray (x - b.center) by simp [y],
      escale,abs_of_pos b.radius_pos,rayLen he,mul_one]
  refine ht (closedBall_subset_cthickening hmem δ ?_)
  rw [mem_closedBall,dist_eq_norm]
  refine (norm_le_e _).trans ?_
  have hxy : x - y = (euclidean (x - b.center) - b.radius) • ray (x - b.center) := by
    rw [sub_smul,rayMul he]
    unfold y
    abel
  rw [hxy,escale,abs_of_pos (sub_pos.mpr hy),rayLen he,mul_one]
  linarith

/-- The exterior of any finite disjoint configuration of closed balls is
preconnected in dimension at least two. -/
theorem exterior_preconnected (hn : 2 ≤ n) (c : Configuration n) :
    IsPreconnected (exterior c) := by
  rcases c with ⟨l,h⟩
  induction l with
  | nil =>
    simpa [exterior,Configuration.carrier] using
      (isPreconnected_univ : IsPreconnected (univ : Set (Point n)))
  | cons b l ih =>
    obtain ⟨hdis,hp⟩ := List.pairwise_cons.mp h
    let c' : Configuration n := ⟨l,hp⟩
    have hb : b.carrier ⊆ exterior c' := by
      intro x hx h'
      obtain ⟨a,ha,hx'⟩ := mem_iUnion₂.mp h'
      exact Set.disjoint_left.mp (hdis a ha) hx hx'
    have he : exterior (⟨b :: l,h⟩ : Configuration n) = exterior c' \ b.carrier := by
      ext x
      simp [exterior,Configuration.carrier,c']
      tauto
    rw [he]
    exact excise_ball hn (ih hp) (exterior_open c') b hb

end Continuation
end Conservation
end Passive
end
