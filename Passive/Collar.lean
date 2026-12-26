import Passive.Cutoff

/-! Preserving access to the cutoff sources when thickening an observation set. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
namespace Passive
namespace Runge
variable {n : ℕ} {K : Set (Point n)} {k : ℝ}
open Complex (I)

variable {E F : Set (Point n)} {j : Fin n}

theorem Visible.mono {K' E' : Set (Point n)} (h : Visible K E j) (hK : K' ⊆ K)
    (hE : E' ⊆ E) : Visible K' E' j := by
  intro y hy R
  obtain ⟨S,hs,hc,hys,hz⟩ := h y (hE hy) R
  exact ⟨S,hs,hc.trans (compl_subset_compl.mpr hK),hys,hz⟩

theorem Visible.attach {y : Point n} (h : Visible K E j) (hy : y ∈ E) (hf : y ∈ F)
    (hc : IsPreconnected F) (hd : F ⊆ Kᶜ) : Visible K F j := by
  intro x hx R
  obtain ⟨S,hs,hsk,hys,z,hz,hr⟩ := h y hy R
  exact ⟨S ∪ F,IsPreconnected.union y hys hf hs hc,
    Set.union_subset hsk hd,Or.inr hx,z,Or.inl hz,hr⟩

theorem small_collar (hK : IsClosed K) {x : Point n} (hx : x ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ x ∉ cthickening δ K := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hK.isOpen_compl.mem_nhds hx)
  refine ⟨r/2, half_pos hr, ?_⟩
  intro hc
  have ht := cthickening_subset_thickening (δ₁ := ⟨r/2,(half_pos hr).le⟩)
    (δ₂ := r) (half_lt_self hr) K hc
  obtain ⟨y,hy,hd⟩ := mem_thickening_iff.mp ht
  exact h (mem_ball.mpr ((dist_comm _ _).trans_lt hd)) hy

theorem visible_collar_point (hK : IsCompact K) (h : IsPreconnected Kᶜ)
    (j : Fin n) (x : Point n) (hx : x ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ U ∈ 𝓝 x, Visible (cthickening δ K) U j := by
  let W : Set (Point n) := {p | ∃ δ : ℝ, 0 < δ ∧ ∃ U ∈ 𝓝 p, Visible (cthickening δ K) U j}
  have hw : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨δ,hδ,U,hU,hv⟩
    filter_upwards [eventually_eventually_nhds.mpr hU] with p hp
    exact ⟨δ,hδ,U,hp,hv⟩
  have hne : (Kᶜ ∩ W).Nonempty := by
    obtain ⟨R,hR⟩ := (hK.cthickening (r := 1)).isBounded.subset_ball 0
    let Y := {p : Point n | R < p j}
    have hsub : Y ⊆ (cthickening 1 K)ᶜ := by
      intro p hp hc
      have hnorm := hR hc
      rw [mem_ball, dist_zero_right] at hnorm
      exact not_lt_of_ge ((le_abs_self (p j)).trans
        ((show |p j| ≤ ‖p‖ by simpa using norm_le_pi_norm p j).trans hnorm.le)) hp
    have hconv : Convex ℝ Y := convex_halfSpace_gt
      (f := fun p : Point n => p j) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ R
    let p : Point n := fun _ => R + 1
    have hp : p ∈ Y := lt_add_one R
    have ho : IsOpen Y := isOpen_lt continuous_const (continuous_apply j)
    refine ⟨p,fun hk => hsub hp (mem_cthickening_of_dist_le p p 1 K hk (by simp)),
      1,one_pos,Y,ho.mem_nhds hp,?_⟩
    intro y hy b
    exact ⟨Y,hconv.isPreconnected,hsub,hy,fun _ => max R b + 1,
      (le_max_left R b).trans_lt (lt_add_one _),(le_max_right R b).trans_lt (lt_add_one _)⟩
  have hcl : closure W ∩ Kᶜ ⊆ W := by
    rintro p ⟨hp,hpK⟩
    obtain ⟨r,hr,hrp⟩ := small_collar hK.isClosed hpK
    obtain ⟨s,hs,hsr⟩ := Metric.mem_nhds_iff.mp (isClosed_cthickening.isOpen_compl.mem_nhds hrp)
    obtain ⟨y,hy,δ,hδ,U,hU,hv⟩ := mem_closure_iff_nhds.mp hp _ (ball_mem_nhds p hs)
    refine ⟨min r δ,lt_min hr hδ,ball p s,ball_mem_nhds p hs,?_⟩
    apply (hv.mono (cthickening_mono (min_le_right r δ) K) Subset.rfl).attach
      (mem_of_mem_nhds hU) hy (convex_ball _ _).isPreconnected
    exact hsr.trans (compl_subset_compl.mpr (cthickening_mono (min_le_left r δ) K))
  exact h.subset_of_closure_inter_subset hw hne hcl hx


/-- Every compact set of cutoff sources stays visible after a small
thickening. This does not assume that the thickening itself has no holes. -/
theorem visible_collar (hK : IsCompact K) (h : IsPreconnected Kᶜ) (j : Fin n)
    (hE : IsCompact E) (hd : Disjoint K E) :
    ∃ δ : ℝ, 0 < δ ∧ Visible (cthickening δ K) E j := by
  apply hE.induction_on (p := fun F => ∃ δ : ℝ, 0 < δ ∧ Visible (cthickening δ K) F j)
  · exact ⟨1,one_pos,fun _ he => he.elim⟩
  · rintro s t hst ⟨δ,hδ,hv⟩
    exact ⟨δ,hδ,hv.mono Subset.rfl hst⟩
  · rintro s t ⟨a,ha,hu⟩ ⟨b,hb,hv⟩
    refine ⟨min a b,lt_min ha hb,?_⟩
    intro y hy
    rcases hy with hys|hyt
    · exact (hu.mono (cthickening_mono (min_le_left a b) K) Subset.rfl) y hys
    · exact (hv.mono (cthickening_mono (min_le_right a b) K) Subset.rfl) y hyt
  · intro x hx
    obtain ⟨r,hr,U,hU,hv⟩ := visible_collar_point hK h j x
      (fun hm => Set.disjoint_left.mp hd hm hx)
    exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,r,hr,hv⟩

end Runge
end Passive
end
