import Passive.TraceProblem

/-! Solvability and smoothness for every configuration in the original problem. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

lemma apart_of_disjoint {a b : Ball n} (h : a.disjoint b) :
    a.radius + b.radius < euclidean (a.center - b.center) := by
  by_contra! hd
  have ha := a.radius_pos
  have hb := b.radius_pos
  have hp : 0 < a.radius + b.radius := by positivity
  let d := a.center - b.center
  let x := b.center + (b.radius / (a.radius + b.radius)) • d
  have hx : x - a.center = -(a.radius / (a.radius + b.radius)) • d := by
    have ht : -(a.radius / (a.radius + b.radius)) = b.radius / (a.radius + b.radius) - 1 := by
      field_simp
      ring
    rw [ht,sub_smul,one_smul]
    unfold x d
    abel
  refine (Set.disjoint_left.mp h) (show x ∈ a.carrier from ?_) ?_
  · change euclidean (x - a.center) ≤ a.radius
    rw [hx,escale,abs_neg,abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ a.radius / (a.radius + b.radius))).trans_eq
      (div_mul_cancel₀ _ hp.ne')
  change euclidean (x - b.center) ≤ b.radius
  rw [show x - b.center = _ from add_sub_cancel_left _ _,escale,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ b.radius / (a.radius + b.radius))).trans_eq
    (div_mul_cancel₀ _ hp.ne')

def indexed (c : Configuration n) : Rig n where
  J := Fin c.balls.length
  inst := inferInstance
  b := c.balls.get
  apart := by
    intro i j h
    have hd := List.pairwise_iff_get.mp c.pairwise_disjoint
    rcases lt_or_gt_of_ne h with h|h
    · exact apart_of_disjoint (hd i j h)
    · exact apart_of_disjoint (Disjoint.symm (hd j i h))

lemma indexed_mem (c : Configuration n) {b : Ball n} :
    b ∈ c.balls ↔ ∃ i, (indexed c).b i = b := List.mem_iff_get

lemma indexed_zone (c : Configuration n) : exterior c = (indexed c).zone := by
  have he : c.carrier = (indexed c).config.carrier := by
    ext x
    simp only [Configuration.carrier,mem_iUnion,(indexed c).memConfig,indexed_mem c]
  rw [←Rig.exteriorConfig,exterior,exterior,he]

theorem smooth_existence (hn : 2 ≤ n) (P : ExternalDirichletProblem n) :
    ∃ U : ScatteringSolution P, ContDiffOn ℝ ∞ U.total (exterior P.configuration) ∧
      ContDiffOn ℝ ∞ U.scattered (exterior P.configuration) := by
  let A := indexed P.configuration
  have he : exterior P.configuration = A.zone := indexed_zone _
  obtain ⟨U,hU⟩ := solve_data A hn P.frequency_pos (A.input P.k P.direction)
  let p := planeWave P.k P.direction
  let t := A.zone.indicator (fun y => p y + U.f y)
  let s := fun y => t y - p y
  have ht (x : Point n) (hx : x ∈ A.zone) : t =ᶠ[𝓝 x] (fun y => p y + U.f y) := by
    filter_upwards [A.zoneOpen.mem_nhds hx] with y hy using indicator_of_mem hy _
  have hs (x : Point n) (hx : x ∈ A.zone) : s =ᶠ[𝓝 x] U.f := by
    filter_upwards [ht x hx] with y hy
    rw [show s y = t y - p y from rfl,hy,add_sub_cancel_left]
  have htr (x : Point n) (hx : x ∈ A.zone) : Regular P.k t x :=
    ((Finish.plane_regular P.k P.direction_unit x).add (U.smooth x hx)).congr (ht x hx)
  have hsr (x : Point n) (hx : x ∈ A.zone) : Regular P.k s x :=
    (U.smooth x hx).congr (hs x hx)
  have hout : Radiates P.k s := by
    refine ⟨A.eventuallyZone.mono hsr, U.out.limit.congr' ?_⟩
    filter_upwards [A.eventuallyZone] with x hx
    rw [rad,rad,D,D,(hs x hx).eq_of_nhds,(hs x hx).fderiv_eq]
  have hz : SoundSoft P.configuration t := by
    intro b hb x hx
    obtain ⟨i,rfl⟩ := (indexed_mem P.configuration).mp hb
    have hnot : x ∉ A.zone := fun h => (h i).ne hx.symm
    have hw : t x = 0 := indicator_of_notMem hnot _
    refine ⟨hw,?_⟩
    rw [he]
    change Tendsto t (𝓝[A.zone] x) (𝓝 (t x))
    rw [hw]
    have htrace : Tendsto U.f (𝓝[A.zone] x) (𝓝 (-p x)) := by
      obtain ⟨v,rfl⟩ := Finish.boundary_rim hx
      have h := U.trace i v
      rw [hU] at h
      exact h
    have hp : ContinuousWithinAt p A.zone x :=
      (planeWave_contDiff _ _).continuous.continuousWithinAt
    have hsum := hp.tendsto.add htrace
    rw [add_neg_cancel] at hsum
    apply hsum.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy using (indicator_of_mem hy (fun z => p z + U.f z)).symm
  refine ⟨⟨s,t,fun x => (add_sub_cancel _ _).symm,?_,?_,?_,?_,hz,hout.sommerfeld⟩,?_,?_⟩
  · rw [he]
    exact Finish.smooth_of_regular htr 2
  · rw [he]
    exact Finish.smooth_of_regular hsr 2
  · rw [he]
    exact fun x hx => (htr x hx).pde
  · rw [he]
    exact fun x hx => (hsr x hx).pde
  · change ContDiffOn ℝ ∞ t (exterior P.configuration)
    rw [he]
    exact fun x hx => (htr x hx).smooth.contDiffWithinAt
  · change ContDiffOn ℝ ∞ s (exterior P.configuration)
    rw [he]
    exact fun x hx => (hsr x hx).smooth.contDiffWithinAt

end Boundary

variable {n : ℕ}

/-- Solvability of the original problem, for any prescribed finite configuration. -/
theorem exterior_existence (hn : 2 ≤ n) (P : ExternalDirichletProblem n) :
    ExternalDirichletExistence P :=
  ⟨(Boundary.smooth_existence hn P).choose⟩

/-- Uniqueness compares only physically observable exterior values. -/
theorem exists_unique_scattering_solution (hn : 2 ≤ n) (P : ExternalDirichletProblem n) :
    ∃ U : ScatteringSolution P, ∀ V : ScatteringSolution P,
      Set.EqOn U.total V.total (exterior P.configuration) ∧
      Set.EqOn U.scattered V.scattered (exterior P.configuration) :=
  exists_unique_scattering_solution_of_wellposed
    (exterior_existence hn P) (exterior_unique hn P)

/-- Every classical solution in the original definition is smooth in the open exterior. -/
theorem exterior_smooth (hn : 2 ≤ n) {P : ExternalDirichletProblem n}
    (U : ScatteringSolution P) :
    ContDiffOn ℝ ∞ U.total (exterior P.configuration) ∧
    ContDiffOn ℝ ∞ U.scattered (exterior P.configuration) := by
  obtain ⟨V,ht,hs⟩ := Boundary.smooth_existence hn P
  have h := exterior_unique hn P
  exact ⟨ht.congr (fun _ hx => scattering_solution_total_eq_of_rellichUnique h U V hx),
    hs.congr (fun _ hx => h U V hx)⟩
end Passive
end
