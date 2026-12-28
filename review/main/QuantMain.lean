import Passive.FirstSamples
import Passive.TranslatedShell

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
open Passive Passive.Physical Passive.Physical.Layer Passive.Cavity Passive.Move

namespace A1Quant

variable {n : ℕ} {k a b R ε : ℝ} {d : Point n}
  {K U : Set (Point n)} {S : Finset (Point n)} {u : Point n → ℂ}

/- A list of disjoint positive-radius closed balls counts distinct centers. -/
theorem centers_injective (c : Configuration n) :
    Function.Injective (fun i : Fin c.balls.length => (c.balls.get i).center) := by
  intro i j h
  by_contra hij
  have he := (Boundary.indexed c).apart i j hij
  change (c.balls.get i).radius + (c.balls.get j).radius <
    euclidean ((c.balls.get i).center - (c.balls.get j).center) at he
  change (c.balls.get i).center = (c.balls.get j).center at h
  rw [h, sub_self, ezero] at he
  exact (add_pos (c.balls.get i).radius_pos (c.balls.get j).radius_pos).not_ge he.le

/- Convert center/radius inequalities to strict bounds on every pair of material points. -/
theorem material_gaps {c : Configuration n}
    (hc : c.clearance K b) (hs : Equal.Separated c R) :
    (∀ p ∈ c.balls, ∀ x ∈ K, ∀ y ∈ p.carrier, b < euclidean (x - y)) ∧
    (∀ p ∈ c.balls, ∀ q ∈ c.balls, p ≠ q →
      ∀ x ∈ p.carrier, ∀ y ∈ q.carrier, R < euclidean (x - y)) := by
  constructor
  · intro p hp x hx y hy
    change euclidean (y - p.center) ≤ p.radius at hy
    linarith [hc.2 p hp x hx, etris x y p.center]
  · intro p hp q hq hne x hx y hy
    change euclidean (x - p.center) ≤ p.radius at hx
    change euclidean (y - q.center) ≤ q.radius at hy
    rw [ecomm] at hx
    linarith [hs p hp q hq hne, etris p.center x q.center, etris x y q.center]

/- Keep the actual incident wave and the original radiation and boundary predicates. -/
theorem physical_laws {P : ExternalDirichletProblem n}
    (hp : P.k = k) (hd : P.direction = d) (V : ScatteringSolution P) :
    (∀ x, V.total x = Complex.exp (Complex.I * (k * dot d x : ℂ)) + V.scattered x) ∧
    HelmholtzEquation k V.total (exterior P.configuration) ∧
    HelmholtzEquation k V.scattered (exterior P.configuration) ∧
    (∀ p ∈ P.configuration.balls, ∀ x ∈ p.boundary,
      V.total x = 0 ∧ ContinuousWithinAt V.total (exterior P.configuration) x) ∧
    Sommerfeld n k V.scattered := by
  subst k
  subst d
  exact ⟨V.decomposition, V.total_helmholtz, V.scattered_helmholtz, V.sound_soft, V.outgoing⟩

/- Fixed geometry, no exceptional frequencies or inverse hypothesis. -/
theorem fixed_geometry (hn : 2 ≤ n) (P : ExternalDirichletProblem n) :
    Nonempty (ScatteringSolution P) ∧
    ∀ V W : ScatteringSolution P,
      EqOn V.scattered W.scattered (exterior P.configuration) ∧
      EqOn V.total W.total (exterior P.configuration) ∧
      ∀ l : List (Fin n), EqOn (iteratedDirectionalDerivative l V.total)
        (iteratedDirectionalDerivative l W.total) (exterior P.configuration) :=
  ⟨exterior_existence hn P, fun V W => ⟨exterior_unique hn P V W,
    scattering_solution_total_eq_of_rellichUnique (exterior_unique hn P) V W,
    exterior_jets hn V W⟩⟩

theorem fixed_trace (hn : 2 ≤ n) (hk : 0 < k) (A : Rig n) (v : A.Input) :
    ∃ W : Beam A k, W.edge = v ∧
      ∀ Z : Beam A k, Z.edge = v → EqOn W.f Z.f A.zone := by
  obtain ⟨W, h⟩ := Boundary.solve_data A hn hk v
  exact ⟨W, h, fun Z hz => Boundary.trace_unique A hn hk W Z (h.trans hz.symm)⟩

/- Independent quantification of both geometric margins, count, orders and solution.
   The explicit margin 1 and half tolerance avoid any compactness/supremum inference. -/
theorem simultaneous (ha : 0 < a) (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hne : K.Nonempty) (hc : IsCompact K) (hcc : IsConnected Kᶜ)
    (ho : IsOpen U) (hi : K ⊆ U) (hu : ContDiffOn ℝ 2 u U) (hp : HelmholtzEquation k u U)
    (hS : (S : Set (Point n)) ⊆ K) (m j p : ℕ) (he : 0 < ε) (hb : 0 < b) (R : ℝ) :
    ∃ P : ExternalDirichletProblem n,
      P.k = k ∧ P.direction = d ∧ K ⊆ exterior P.configuration ∧
      P.configuration.clearance K b ∧ p < P.configuration.balls.length ∧
      (∀ z ∈ P.configuration.balls, z.radius = a) ∧
      (∀ z ∈ P.configuration.balls, ∀ x ∈ K, ∀ y ∈ z.carrier, b + 1 < euclidean (x - y)) ∧
      (∀ z ∈ P.configuration.balls, ∀ w ∈ P.configuration.balls, z ≠ w →
        ∀ x ∈ z.carrier, ∀ y ∈ w.carrier, R + 1 < euclidean (x - y)) ∧
      Nonempty (ScatteringSolution P) ∧ RellichUnique P ∧
      ∀ V : ScatteringSolution P,
        ContDiffOn ℝ ∞ V.total (exterior P.configuration) ∧
        ContDiffOn ℝ ∞ V.scattered (exterior P.configuration) ∧
        (∀ l : List (Fin n), l.length ≤ m → ∀ x ∈ K,
          ‖iteratedDirectionalDerivative l V.total x -
            iteratedDirectionalDerivative l u x‖ < ε / 2) ∧
        ∀ x ∈ S, ∀ l : List (Fin n), l.length ≤ j →
          iteratedDirectionalDerivative l V.total x = iteratedDirectionalDerivative l u x := by
  have h := interpolate_classical hn hk hd hne hc hcc ho hi hu hp hS m j (p+1) (half_pos he)
  obtain ⟨P,hk',hd',hc',hq,ha',hr,hex,huq,hv⟩ :=
    h a ha (b+1) (add_pos hb zero_lt_one) (R+1)
  have hg := material_gaps hc' hr
  have hclear : P.configuration.clearance K b :=
    ⟨hb, fun z hz x hx => (lt_add_one b).trans (hc'.2 z hz x hx)⟩
  refine ⟨P,hk',hd',clearance_in_exterior hclear,hclear,hq,ha',hg.1,hg.2,hex,huq,?_⟩
  intro V
  exact ⟨(hv V).1,(exterior_smooth hn V).2,
    fun l hl x hx => (hv V).2.1.2 ⟨l,hl⟩ x hx,(hv V).2.2⟩

/- An empty sample set and order zero require no inhabitance of sample coordinates. -/
theorem empty_zero (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (hne : K.Nonempty) (hc : IsCompact K) (hcc : IsConnected Kᶜ)
    (ho : IsOpen U) (hi : K ⊆ U) (hu : ContDiffOn ℝ 2 u U) (hp : HelmholtzEquation k u U)
    (he : 0 < ε) :
    Interpolation k d K u ∅ 0 0 0 ε :=
  interpolate_classical hn hk hd hne hc hcc ho hi hu hp (by simp) 0 0 0 he

theorem fixed_dimension_zero {r : ℝ} (hr : 0 < r)
    (f : Metric.closedBall (0 : Fin 0 → ℝ) r → (Fin 0 → ℝ))
    (hf : Continuous f) (h : ∀ x, ‖f x‖ ≤ r) :
    ∃ x, f x = x.val :=
  Passive.Brouwer.fixed_point hr f hf h

#print axioms centers_injective
#print axioms material_gaps
#print axioms physical_laws
#print axioms fixed_geometry
#print axioms fixed_trace
#print axioms simultaneous
#print axioms empty_zero
#print axioms fixed_dimension_zero

end A1Quant
end
