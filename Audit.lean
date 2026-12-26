import Passive.Runge
import Mathlib.Analysis.Normed.Module.Connected

open Passive
noncomputable section
namespace Regression

def e : Point2 := fun i => if i = 0 then 1 else 0

theorem e_unit : dot e e = 1 := by norm_num [dot, e, Fin.sum_univ_two]

theorem zero_direction_excluded : ¬ UnitDirection2D 0 := by
  simp [UnitDirection2D, dot]

theorem corner_outside :
    (fun _ => 1 : Point2) ∉ (Ball.mk 0 1 zero_lt_one).carrier := by
  intro h
  change euclidean ((fun _ => 1 : Point2) - 0) ≤ 1 at h
  rw [sub_zero] at h
  have hsq := euclidean_sq (fun _ => 1 : Point2)
  norm_num [dot, Fin.sum_univ_two] at hsq
  have hnonneg : 0 ≤ euclidean (fun _ => 1 : Point2) := Real.sqrt_nonneg _
  nlinarith

/-- A nonempty compact target of arbitrary order with connected complement. -/
def incidentTarget (m : ℕ) : HelmholtzTarget2D m 1 where
  carrier := {0}
  neighborhood := Set.univ
  field := planeWave 1 e
  carrier_nonempty := Set.singleton_nonempty _
  carrier_compact := isCompact_singleton
  carrier_subset_neighborhood := Set.subset_univ _
  neighborhood_open := isOpen_univ
  field_smooth := (planeWave_contDiff 1 e).contDiffOn
  jet_smooth := (planeWave_contDiff_order m 1 e).contDiffOn
  complement_connected := by
    apply isConnected_compl_singleton_of_one_lt_rank
    change 1 < Module.rank ℝ (Fin 2 → ℝ)
    rw [rank_fin_fun]
    norm_num
  helmholtz := helmholtzEquation_planeWave 1 e e_unit

def free : ExternalDirichletProblem 2 :=
  ⟨1,e,⟨[],by simp⟩,zero_lt_one,e_unit⟩

def freeSolution : ScatteringSolution free where
  scattered := fun _ => 0
  total := planeWave 1 e
  decomposition := by intro x; simp [free]
  total_smooth := (planeWave_contDiff 1 e).contDiffOn
  scattered_smooth := contDiffOn_const
  total_helmholtz := externalDirichletProblem_incident_helmholtz free
  scattered_helmholtz := by
    apply (helmholtzEquation2D_iff _ _ _).mp
    intro x _
    change laplacian2D (constantField2D 0) x + _ = _
    rw [constantField2D_laplacian_zero]
    simp
  sound_soft := by simp [SoundSoft, free]
  outgoing := by
    intro ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro x _
    rw [fderiv_const_apply]
    simpa using hε

theorem exact_incident (m : ℕ) {ε b₀ : ℝ} (he : 0 < ε) (hb : 0 < b₀) :
    Nonempty (SynthesisWitness 2 m 1 e (incidentTarget m).carrier
      (incidentTarget m).jets ε b₀) := by
  refine ⟨⟨free, ⟨rfl,rfl⟩, ⟨freeSolution, ⟨hb, by simp [free]⟩,
    (planeWave_contDiff_order m 1 e).contDiffOn, ⟨he, ?_⟩⟩⟩⟩
  intro a x _
  change ‖(incidentTarget m).jets.jet a x - (incidentTarget m).jets.jet a x‖ < ε
  simpa using he

theorem cannot_copy_zero_target (m : ℕ) :
    ¬ CmError {0} (⟨freeSolution.total⟩ : JetField 2 m) ⟨fun _ => 0⟩ (1/2) := by
  intro h
  have bad := cm_error_controls_values h 0 (Set.mem_singleton _)
  norm_num [freeSolution, planeWave, dot] at bad

end Regression

#print axioms Passive.euclidean_sq
#print axioms Passive.laplacian2D_eq_laplacian
#print axioms Passive.helmholtzEquation2D_iff
#print axioms Passive.planeWave_contDiff_order
#print axioms Passive.planeWave_contDiff
#print axioms Passive.hasFDerivAt_dot
#print axioms Passive.hasFDerivAt_planeWave
#print axioms Passive.directionalDerivative_planeWave
#print axioms Passive.secondDirectionalDerivative_planeWave
#print axioms Passive.laplacian_planeWave
#print axioms Passive.helmholtzEquation_planeWave
#print axioms Passive.helmholtzEquation_planeWave2D
#print axioms Passive.externalDirichletProblem_incident_helmholtz
#print axioms Passive.sound_soft_boundary_is_zero
#print axioms Passive.scattering_difference_is_sound_soft
#print axioms Passive.rellich_unique_scattering
#print axioms Passive.rellichUnique_of_zero_kernel_and_difference_closure
#print axioms Passive.exterior_open
#print axioms Passive.exterior_far
#print axioms Passive.helmholtz_sub
#print axioms Passive.scattering_difference_closure
#print axioms Passive.rellichUnique_of_zero_kernel
#print axioms Passive.scattering_solution_total_eq_of_rellichUnique
#print axioms Passive.exists_unique_scattering_solution_of_wellposed
#print axioms Passive.exists_unique_scattering_solution_of_rellich_certificate
#print axioms Passive.scattered_not_identically_zero
#print axioms Passive.accessible_boundary
#print axioms Passive.nonempty_obstacle_scatters
#print axioms Passive.cm_error_triangle
#print axioms Passive.cm_error_controls_values
#print axioms Passive.cm_error_restricts_to_finite_jet
#print axioms Passive.helmholtz_target_jets_are_derivatives
#print axioms Passive.helmholtz_target_value_is_helmholtz
#print axioms Passive.clearance_in_exterior
#print axioms Passive.synthesis_value_error
#print axioms Passive.synthesis_from_analytic_interfaces
#print axioms Passive.helmholtz_runge_gives_finite_jet
#print axioms Passive.runge_and_passive_2d
#print axioms Passive.helmholtz_runge_and_exterior_realizer
#print axioms Passive.discreteHerglotz2D_add
#print axioms Passive.not_uniformly_approximable_of_lipschitz_invariant
#print axioms Passive.one_not_uniformly_approximable_by_zero
#print axioms Passive.constantField2D_laplacian_zero
#print axioms Passive.nonzero_constant_not_helmholtz2D
#print axioms Regression.e_unit
#print axioms Regression.zero_direction_excluded
#print axioms Regression.corner_outside
#print axioms Regression.incidentTarget
#print axioms Regression.freeSolution
#print axioms Regression.exact_incident
#print axioms Regression.cannot_copy_zero_target

noncomputable section
namespace Independent
variable {n m : ℕ}

/-- Even on a thin nonempty set, no zero-scattering witness can fit zero at tolerance 1. -/
theorem zero_target_needs_scattering {K : Set (Point n)} (hK : K.Nonempty)
    {k ε b₀ : ℝ} {d : Point n} (he : ε ≤ 1)
    (w : SynthesisWitness n m k d K ⟨fun _ => 0⟩ ε b₀) :
    ¬ Set.EqOn w.witness.solution.scattered (fun _ => 0) (exterior w.problem.configuration) := by
  intro hz
  obtain ⟨x,hx⟩ := hK
  have h := synthesis_value_error w x hx
  have ex := clearance_in_exterior w.witness.clearance hx
  rw [w.witness.solution.decomposition, hz ex] at h
  have hh : ‖planeWave w.problem.k w.problem.direction x‖ < ε := by simpa using h
  have hnorm : ‖planeWave w.problem.k w.problem.direction x‖ = 1 := by
    simp [planeWave, Complex.norm_exp]
  exact (not_lt_of_ge he) (hnorm ▸ hh)

/-- Examples of agreement at a point but disagreement at first derivative. -/
def e : Point2 := fun i => if i = 0 then 1 else 0
theorem opposite_directions : UnitDirection2D e ∧ UnitDirection2D (-e) := by
  norm_num [UnitDirection2D, e, dot, Fin.sum_univ_two]

theorem agree_at_origin :
    planeWave 1 e 0 = planeWave 1 (-e) 0 := by simp [planeWave,dot]

theorem derivative_not_copyable :
    ¬ CmError {0} (⟨planeWave 1 e⟩ : JetField 2 1) ⟨planeWave 1 (-e)⟩ 1 := by
  intro h
  have h1 := h.2 ⟨[0],by simp⟩ 0 (Set.mem_singleton _)
  change ‖directionalDerivative 0 (planeWave 1 e) 0 -
    directionalDerivative 0 (planeWave 1 (-e)) 0‖ < 1 at h1
  rw [directionalDerivative_planeWave, directionalDerivative_planeWave] at h1
  norm_num [e, planeWave, dot, sub_neg_eq_add, ← two_mul, norm_mul] at h1

/-- This conclusion is for the actual exterior, not the ball interior. -/
theorem discontinuous_patch_rejected {P : ExternalDirichletProblem n}
    (hn : P.configuration.balls ≠ []) :
    ¬ ∃ s : ScatteringSolution P, ∀ x ∈ exterior P.configuration, s.scattered x = 0 := by
  rintro ⟨s,hs⟩
  exact nonempty_obstacle_scatters s hn (fun x hx => hs x hx)

#print axioms Independent.zero_target_needs_scattering
#print axioms Independent.opposite_directions
#print axioms Independent.agree_at_origin
#print axioms Independent.derivative_not_copyable
#print axioms Independent.discontinuous_patch_rejected
end Independent

/- Unconditional density and dependency checks on the frozen interfaces. -/
namespace DensityRegression

theorem full_density {n m : ℕ} (hn : 2 ≤ n) (k : ℝ) (hk : 0 < k)
    (d : Point n) (hd : dot d d = 1) (T : HelmholtzTarget n m k)
    (η : ℝ) (hη : 0 < η) :
    ∃ A : WavePacket n, CmError T.carrier (A.output k d m) T.jets η :=
  (Runge.herglotz hn m).approximation k hk d hd T η hη

theorem only_realization {n m : ℕ} (hn : 2 ≤ n) (P : PassiveRealization n m) :
    LocalSynthesis n m := Runge.synthesis_of_realization hn P

theorem converse {n m : ℕ} (h : LocalSynthesis n m) : Nonempty (PassiveRealization n m) :=
  ⟨Runge.realization_of_synthesis h⟩

end DensityRegression

#print axioms DensityRegression.full_density
#print axioms DensityRegression.only_realization
#print axioms DensityRegression.converse
#print axioms Passive.Runge.Freq
#print axioms Passive.Runge.embed
#print axioms Passive.Runge.pairing
#print axioms Passive.Runge.symbol
#print axioms Passive.Runge.axis
#print axioms Passive.Runge.pair_embed
#print axioms Passive.Runge.pair_add
#print axioms Passive.Runge.pair_smul
#print axioms Passive.Runge.pair_comm
#print axioms Passive.Runge.pair_axis
#print axioms Passive.Runge.coord
#print axioms Passive.Runge.charFun
#print axioms Passive.Runge.charFun_apply
#print axioms Passive.Runge.charFun_diff
#print axioms Passive.Runge.Functional
#print axioms Passive.Runge.transform
#print axioms Passive.Runge.transform_diff
#print axioms Passive.Runge.KillsSphere
#print axioms Passive.Runge.entire_zero_of_real
#print axioms Passive.Runge.circle_param
#print axioms Passive.Runge.KillsSphere.circle
#print axioms Passive.Runge.unitAxis
#print axioms Passive.Runge.embed_axis
#print axioms Passive.Runge.embed_smul
#print axioms Passive.Runge.dot_smul
#print axioms Passive.Runge.dot_comm
#print axioms Passive.Runge.dot_scale
#print axioms Passive.Runge.dot_unitAxis
#print axioms Passive.Runge.dot_unitAxis_self
#print axioms Passive.Runge.KillsSphere.line_zero
#print axioms Passive.Runge.KillsSphere.tangent
#print axioms Passive.Runge.symbol_normal
#print axioms Passive.Runge.exists_complex_root
#print axioms Passive.Runge.KillsSphere.quotient_normal
#print axioms Passive.Runge.perp
#print axioms Passive.Runge.perp_shift
#print axioms Passive.Runge.shift
#print axioms Passive.Runge.shift_eq
#print axioms Passive.Runge.shift_ofReal
#print axioms Passive.Runge.KillsSphere.division
#print axioms Passive.Runge.symbol_roots
#print axioms Passive.Runge.safe_circle
#print axioms Passive.Runge.shift_pair
#print axioms Passive.Runge.norm_charFun_shift
#print axioms Passive.Runge.norm_charFun_real
#print axioms Passive.Runge.Division.bound
#print axioms Passive.Runge.continuous_shift
#print axioms Passive.Runge.continuous_symbol
#print axioms Passive.Runge.Division.measurable
#print axioms Passive.Runge.diff_integral
#print axioms Passive.Runge.gauss
#print axioms Passive.Runge.mass
#print axioms Passive.Runge.embed_gauss
#print axioms Passive.Runge.gauss_integrable
#print axioms Passive.Runge.gauss_integral
#print axioms Passive.Runge.mass_pos
#print axioms Passive.Runge.mass_decay
#print axioms Passive.Runge.dot_nonneg
#print axioms Passive.Runge.coord_le_dot
#print axioms Passive.Runge.gauss_pos
#print axioms Passive.Runge.symbol_shift_re
#print axioms Passive.Runge.bound_char_coordinate
#print axioms Passive.Runge.Division.integrand
#print axioms Passive.Runge.Division.heat
#print axioms Passive.Runge.Division.meas
#print axioms Passive.Runge.Division.shift_norm
#print axioms Passive.Runge.Division.shift_integrable_bound
#print axioms Passive.Runge.Division.shift_integrable
#print axioms Passive.Runge.Division.shift_entire
#print axioms Passive.Runge.Division.translate_integral
#print axioms Passive.Runge.Division.far_limit
#print axioms Passive.Runge.Division.real_bound
#print axioms Passive.Runge.line
#print axioms Passive.Runge.pair_line
#print axioms Passive.Runge.dot_sum
#print axioms Passive.Runge.Division.lineNorm
#print axioms Passive.Runge.Division.heat_line
#print axioms Passive.Runge.Division.heat_continuous
#print axioms Passive.Runge.kernel
#print axioms Passive.Runge.kernel_apply
#print axioms Passive.Runge.kernel_real
#print axioms Passive.Runge.exp_diff
#print axioms Passive.Runge.kernel_line
#print axioms Passive.Runge.kernel_meas
#print axioms Passive.Runge.kernel_continuous
#print axioms Passive.Runge.phase
#print axioms Passive.Runge.phase_norm
#print axioms Passive.Runge.phase_continuous
#print axioms Passive.Runge.phase_integrable
#print axioms Passive.Runge.phase_char_integrable
#print axioms Passive.Runge.phase_char
#print axioms Passive.Runge.kernel_fourier
#print axioms Passive.Runge.transform_fourier
#print axioms Passive.Runge.phase_deriv
#print axioms Passive.Runge.Division.int_freq
#print axioms Passive.Runge.transform_bound
#print axioms Passive.Runge.phase_prod_integrable
#print axioms Passive.Runge.Division.heat_diff
#print axioms Passive.Runge.sep
#print axioms Passive.Runge.continuous_sep
#print axioms Passive.Runge.sep_real
#print axioms Passive.Runge.sep_pos
#print axioms Passive.Runge.uniform_sep
#print axioms Passive.Runge.compact_strict
#print axioms Passive.Runge.sep_tube
#print axioms Passive.Runge.mass_bounded
#print axioms Passive.Runge.source_bound
#print axioms Passive.Runge.Division.potential
#print axioms Passive.Runge.Division.potential_analytic
#print axioms Passive.Runge.Division.off_bound
#print axioms Passive.Runge.Division.far_zero
#print axioms Passive.Runge.Visible
#print axioms Passive.Runge.Visible.disjoint
#print axioms Passive.Runge.connected_visible
#print axioms Passive.Runge.Division.zero_visible
#print axioms Passive.Runge.direction_compact
#print axioms Passive.Runge.direction_smooth
#print axioms Passive.Runge.direction_cont
#print axioms Passive.Runge.direction_one
#print axioms Passive.Runge.second_cont
#print axioms Passive.Runge.second_compact
#print axioms Passive.Runge.laplacian_cont
#print axioms Passive.Runge.laplacian_compact
#print axioms Passive.Runge.operator_cont
#print axioms Passive.Runge.operator_compact
#print axioms Passive.Runge.ibp
#print axioms Passive.Runge.ibp₂
#print axioms Passive.Runge.ibp_operator
#print axioms Passive.Runge.phase_eq
#print axioms Passive.Runge.fourier_swap
#print axioms Passive.Runge.Division.transfer
#print axioms Passive.Runge.restriction
#print axioms Passive.Runge.translated
#print axioms Passive.Runge.translated_cont
#print axioms Passive.Runge.gauss_cont
#print axioms Passive.Runge.smooth
#print axioms Passive.Runge.smoothing_dom
#print axioms Passive.Runge.smoothing_cont
#print axioms Passive.Runge.smooth_zero
#print axioms Passive.Runge.scale_mass
#print axioms Passive.Runge.integral_rescale
#print axioms Passive.Runge.smoothing_eq
#print axioms Passive.Runge.Division.pairing_limit
#print axioms Passive.Runge.KillsSphere.annihilate
#print axioms Passive.Runge.closure_of_annihilation
#print axioms Passive.Runge.Direction
#print axioms Passive.Runge.atom
#print axioms Passive.Runge.atom_apply
#print axioms Passive.Runge.value_closure
#print axioms Passive.Runge.packet
#print axioms Passive.Runge.span_packet
#print axioms Passive.Runge.packet_values
#print axioms Passive.Runge.withIncident
#print axioms Passive.Runge.withIncident_eq
#print axioms Passive.Runge.derivative_congr
#print axioms Passive.Runge.iterated_congr
#print axioms Passive.Runge.operator_congr
#print axioms Passive.Runge.Cutoff.disjoint
#print axioms Passive.Runge.exists_cutoff
#print axioms Passive.Runge.value_approximation
#print axioms Passive.Runge.herglotz_values
#print axioms Passive.Runge.Visible.mono
#print axioms Passive.Runge.Visible.attach
#print axioms Passive.Runge.small_collar
#print axioms Passive.Runge.visible_collar_point
#print axioms Passive.Runge.visible_collar
#print axioms Passive.Runge.finite_jet
#print axioms Passive.Runge.jet_contDiff
#print axioms Passive.Runge.jet_cont
#print axioms Passive.Runge.jet_compact
#print axioms Passive.Runge.jet_support
#print axioms Passive.Runge.differentiable_reflect
#print axioms Passive.Runge.derivative_reflect
#print axioms Passive.Runge.conv
#print axioms Passive.Runge.conv_integrable
#print axioms Passive.Runge.conv_derivative
#print axioms Passive.Runge.conv_jet
#print axioms Passive.Runge.uniform_jet_radius
#print axioms Passive.Runge.packet_contDiff
#print axioms Passive.Runge.factor
#print axioms Passive.Runge.packet_jet
#print axioms Passive.Runge.plane_sub
#print axioms Passive.Runge.averaged
#print axioms Passive.Runge.averaged_packet
#print axioms Passive.Runge.packet_pde
#print axioms Passive.Runge.prependIncident
#print axioms Passive.Runge.output_eq
#print axioms Passive.Runge.bump
#print axioms Passive.Runge.bump_smooth
#print axioms Passive.Runge.bump_compact
#print axioms Passive.Runge.bump_support
#print axioms Passive.Runge.integral_bump
#print axioms Passive.Runge.norm_integral_bump
#print axioms Passive.Runge.conv_error
#print axioms Passive.Runge.bump_error
#print axioms Passive.Runge.smooth_error
#print axioms Passive.Runge.choose_eta
#print axioms Passive.Runge.approximation
#print axioms Passive.Runge.herglotz
#print axioms Passive.Runge.packetTarget
#print axioms Passive.Runge.realization_of_synthesis
#print axioms Passive.Runge.synthesis_of_realization
#print axioms Passive.Runge.synthesis_iff_realization

#print axioms Passive.Runge.perp_apply
#print axioms Passive.Runge.shift_zero
#print axioms Passive.Runge.line_real
#print axioms Passive.Runge.Division
#print axioms Passive.Runge.Cutoff
