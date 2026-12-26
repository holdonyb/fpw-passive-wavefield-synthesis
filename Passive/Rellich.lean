import Passive.ExteriorPropagation
import Passive.PoleValue
import Passive.OuterConclusion

/-! Rellich uniqueness and synthesis for every exterior solution of the constructed problem. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n m : ℕ} {k : ℝ} {d : Point n} {K : Set (Point n)}

open Energy Closure
variable {a b r : ℝ} {x y : Point n} {u v : Point n → ℂ} {c : Configuration n}
open scoped ComplexConjugate

theorem exterior_vanish (hn : 2 ≤ n) (hk : 0 < k)
    (hu : ContDiffOn ℝ 2 u (exterior c)) (he : HelmholtzEquation k u (exterior c))
    (hs : Sommerfeld n k u) (h : SoundSoft c u) :
    Set.EqOn u (fun _ => 0) (exterior c) := by
  obtain ⟨R⟩ := exists_radial hn hk
  obtain ⟨t,ht⟩ := exterior_far c
  let a := |t|+1
  let b := a+1
  have ha : 0 < a := by unfold a;positivity
  have hab : a < b := lt_add_one _
  have hfar (z : Point n) (hz : a ≤ euclidean z) : z ∈ exterior c :=
    ht z ((le_abs_self _).trans ((lt_add_one _).le.trans hz))
  have hp (z w : Point n) (hw : w ≠ z) : Regular k (pole R z) w :=
    pole_regular R (epos (sub_ne_zero.mpr hw))
  have hout (z : Point n) (hz : b < euclidean z) :=
    pair_representation hn hk ha hab hz hfar hu he hs h (pole_bound R z)
      (pole_limits R hn z) (hp z)
  have hi (z : Point n) (hz : b < euclidean z) :=
    pair_representation hn hk ha hab hz hfar hu he hs h (conjugate_pole_bound R z)
      (pole_limits R hn z).conjugate (fun w hw => conjugate_regular (hp z w hw))
  have hb : ∀ z ∈ shell n a b, ContDiffAt ℝ 2 u z := fun z hz =>
    hu.contDiffAt ((exterior_open c).mem_nhds (hfar z hz.1))
  have hz := shell_pole_zero R hn hk ha hab hb
    (fun z hzz => (hout z hzz).trans (hi z hzz).symm)
  apply exterior_propagate hn hk hu he
  refine ⟨b+1,fun z hzz => ?_⟩
  have hlt := (lt_add_one b).trans_le hzz
  have hm := (hout z hlt).symm.trans (hz z hlt)
  exact (mul_eq_zero.mp hm).resolve_left (Complex.ofReal_ne_zero.mpr (mass_positive hn).ne')

end Conservation

variable {n : ℕ}

def rellichCertificate (hn : 2 ≤ n) (P : ExternalDirichletProblem n) :
    RellichUniquenessCondition P :=
  ⟨fun _ hu he hs h => Conservation.exterior_vanish hn P.frequency_pos hu he hs h⟩

theorem exterior_unique (hn : 2 ≤ n) (P : ExternalDirichletProblem n) :
    RellichUnique P := rellichUnique_of_zero_kernel (rellichCertificate hn P)

theorem exterior_jets (hn : 2 ≤ n) {P : ExternalDirichletProblem n}
    (U V : ScatteringSolution P) (α : List (Fin n)) :
    EqOn (iteratedDirectionalDerivative α U.total)
      (iteratedDirectionalDerivative α V.total) (exterior P.configuration) := by
  induction α with
  | nil => exact scattering_solution_total_eq_of_rellichUnique (exterior_unique hn P) U V
  | cons i α ih =>
      intro z hz
      have he : iteratedDirectionalDerivative α U.total =ᶠ[𝓝 z]
          iteratedDirectionalDerivative α V.total :=
        ih.eventuallyEq.filter_mono (le_principal_iff.mpr ((exterior_open _).mem_nhds hz))
      simp only [iteratedDirectionalDerivative,List.foldr_cons,directionalDerivative]
      exact congrArg (fun L : Point n →L[ℝ] ℂ => L (Pi.single i 1)) (he.fderiv_eq (𝕜 := ℝ))

theorem synthesis_every_solution {m : ℕ} (hn : 2 ≤ n)
    {k : ℝ} (hk : 0 < k) {d : Point n} (hd : dot d d = 1)
    (T : HelmholtzTarget n m k) {ε b₀ : ℝ} (hε : 0 < ε) (hb : 0 < b₀) :
    ∃ P : ExternalDirichletProblem n,
      P.k = k ∧ P.direction = d ∧ P.configuration.clearance T.carrier b₀ ∧
      Nonempty (ScatteringSolution P) ∧ RellichUnique P ∧
      ∀ V : ScatteringSolution P,
        ContDiffOn ℝ m V.total (exterior P.configuration) ∧
        CmError T.carrier ⟨V.total⟩ T.jets ε := by
  obtain ⟨W⟩ := (local_synthesis hn m).2 k hk d hd T ε b₀ hε hb
  let S := W.witness
  have hu := exterior_unique hn W.problem
  refine ⟨W.problem,W.fixed_incident.1,W.fixed_incident.2,S.clearance,⟨S.solution⟩,hu,?_⟩
  intro V
  refine ⟨S.regularity.congr (fun _ hz =>
    scattering_solution_total_eq_of_rellichUnique hu V S.solution hz),hε,?_⟩
  intro α z hz
  have he := exterior_jets hn V S.solution α.val (clearance_in_exterior S.clearance hz)
  change ‖iteratedDirectionalDerivative α.val V.total z - _‖ < ε
  rw [he]
  exact S.approximation.2 α z hz

end Passive
end
