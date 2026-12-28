import Passive.PhysicalGap
import Passive.FirstSamples
import Passive.TranslatedShell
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

-- Passive/PhysData.lean
#print axioms Passive.Physical.spread
#print axioms Passive.Physical.cis
#print axioms Passive.Physical.outgoingScale
#print axioms Passive.Physical.Radial
#print axioms Passive.Physical.Sph
#print axioms Passive.Physical.poisson
#print axioms Passive.Physical.traceKernel
#print axioms Passive.Physical.traceError
#print axioms Passive.Physical.SphereData
#print axioms Passive.Physical.ray
#print axioms Passive.Physical.focus
#print axioms Passive.Physical.Cloud
#print axioms Passive.Physical.Cloud.mean
#print axioms Passive.Physical.Cloud.sparse
#print axioms Passive.Physical.Profile

-- Passive/PhysGeometry.lean
#print axioms Passive.Physical.Layer.dotPlus
#print axioms Passive.Physical.Layer.dotMinus
#print axioms Passive.Physical.Layer.dotSum
#print axioms Passive.Physical.Layer.dotDiff
#print axioms Passive.Physical.Layer.dotScale
#print axioms Passive.Physical.Layer.dotCont
#print axioms Passive.Physical.Layer.econt
#print axioms Passive.Physical.Layer.enn
#print axioms Passive.Physical.Layer.norm_le_e
#print axioms Passive.Physical.Layer.ezero
#print axioms Passive.Physical.Layer.epos
#print axioms Passive.Physical.Layer.eneg
#print axioms Passive.Physical.Layer.ecomm
#print axioms Passive.Physical.Layer.escale
#print axioms Passive.Physical.Layer.cs
#print axioms Passive.Physical.Layer.etri
#print axioms Passive.Physical.Layer.etris
#print axioms Passive.Physical.Layer.ediff
#print axioms Passive.Physical.Layer.elower
#print axioms Passive.Physical.Layer.region
#print axioms Passive.Physical.Layer.regcompact
#print axioms Passive.Physical.Layer.ebound
#print axioms Passive.Physical.Layer.ue
#print axioms Passive.Physical.Layer.sphcompact
#print axioms Passive.Physical.Layer.rayDot
#print axioms Passive.Physical.Layer.rayLen
#print axioms Passive.Physical.Layer.rayMul
#print axioms Passive.Physical.Layer.rayEval
#print axioms Passive.Physical.Layer.spreadPos
#print axioms Passive.Physical.Layer.cisNorm
#print axioms Passive.Physical.Layer.cisZero
#print axioms Passive.Physical.Layer.cisAdd
#print axioms Passive.Physical.Layer.cisNeg
#print axioms Passive.Physical.Layer.cisCancel
#print axioms Passive.Physical.Layer.cisCont
#print axioms Passive.Physical.Layer.planeCis
#print axioms Passive.Physical.Layer.planeNorm
#print axioms Passive.Physical.Layer.scaleNorm
#print axioms Passive.Physical.Layer.eSmooth
#print axioms Passive.Physical.Layer.eform
#print axioms Passive.Physical.Layer.eform_apply
#print axioms Passive.Physical.Layer.eDeriv
#print axioms Passive.Physical.Layer.radiusDeriv

-- Passive/PhysRegular.lean
#print axioms Passive.Physical.Layer.D
#print axioms Passive.Physical.Layer.Regular
#print axioms Passive.Physical.Layer.dsmooth
#print axioms Passive.Physical.Layer.dif
#print axioms Passive.Physical.Layer.dcongr
#print axioms Passive.Physical.Layer.dcomm
#print axioms Passive.Physical.Layer.op_d
#print axioms Passive.Physical.Layer.Regular.d
#print axioms Passive.Physical.Layer.Regular.congr
#print axioms Passive.Physical.Layer.eventually_diff
#print axioms Passive.Physical.Layer.dplus
#print axioms Passive.Physical.Layer.dmul
#print axioms Passive.Physical.Layer.Regular.add
#print axioms Passive.Physical.Layer.Regular.mul
#print axioms Passive.Physical.Layer.zeroReg
#print axioms Passive.Physical.Layer.Regular.sum

-- Passive/PhysPole.lean
#print axioms Passive.Physical.Layer.pole
#print axioms Passive.Physical.Layer.slope
#print axioms Passive.Physical.Layer.fsmooth
#print axioms Passive.Physical.Layer.dfsmooth
#print axioms Passive.Physical.Layer.pole_smooth
#print axioms Passive.Physical.Layer.Drad
#print axioms Passive.Physical.Layer.pole_d
#print axioms Passive.Physical.Layer.slope_has
#print axioms Passive.Physical.Layer.dlin
#print axioms Passive.Physical.Layer.eNear
#print axioms Passive.Physical.Layer.pole_dd
#print axioms Passive.Physical.Layer.pole_regular
#print axioms Passive.Physical.Layer.dip_regular
#print axioms Passive.Physical.Layer.rim
#print axioms Passive.Physical.Layer.outside
#print axioms Passive.Physical.Layer.openOutside
#print axioms Passive.Physical.Layer.onrim
#print axioms Passive.Physical.Layer.rimLower
#print axioms Passive.Physical.Layer.rimAway
#print axioms Passive.Physical.Layer.dipWt
#print axioms Passive.Physical.Layer.monoWt
#print axioms Passive.Physical.Layer.centWt
#print axioms Passive.Physical.Layer.free
#print axioms Passive.Physical.Layer.freeReg
#print axioms Passive.Physical.Layer.smDot
#print axioms Passive.Physical.Layer.freeSmooth

-- Passive/PhysAverage.lean
#print axioms Passive.Physical.Layer.Density
#print axioms Passive.Physical.Layer.Family
#print axioms Passive.Physical.Layer.dx
#print axioms Passive.Physical.Layer.Family.next
#print axioms Passive.Physical.Layer.Family.differential
#print axioms Passive.Physical.Layer.Family.cont
#print axioms Passive.Physical.Layer.avg
#print axioms Passive.Physical.Layer.cInt
#print axioms Passive.Physical.Layer.Family.bound
#print axioms Passive.Physical.Layer.Family.avgHas
#print axioms Passive.Physical.Layer.Family.avgSmooth
#print axioms Passive.Physical.Layer.dX
#print axioms Passive.Physical.Layer.Family.dir
#print axioms Passive.Physical.Layer.Family.dir_eq
#print axioms Passive.Physical.Layer.Family.dir2_eq
#print axioms Passive.Physical.Layer.Family.avgD
#print axioms Passive.Physical.Layer.Family.avgD2
#print axioms Passive.Physical.Layer.Family.reg
#print axioms Passive.Physical.Layer.surface
#print axioms Passive.Physical.Layer.surfaceFamily
#print axioms Passive.Physical.Layer.avgReg
#print axioms Passive.Physical.Layer.probNorm
#print axioms Passive.Physical.Layer.avgBound
#print axioms Passive.Physical.Layer.Family.avgSub
#print axioms Passive.Physical.Layer.rad
#print axioms Passive.Physical.Layer.Family.avgRad

-- Passive/PhysRadiation.lean
#print axioms Passive.Physical.Layer.vanMul
#print axioms Passive.Physical.Layer.vanDiv
#print axioms Passive.Physical.Layer.ratioOne
#print axioms Passive.Physical.Layer.farSub
#print axioms Passive.Physical.Layer.farRatio
#print axioms Passive.Physical.Layer.rayself
#print axioms Passive.Physical.Layer.rayAlign
#print axioms Passive.Physical.Layer.scaleChange
#print axioms Passive.Physical.Layer.farSlope
#print axioms Passive.Physical.Layer.farDD
#print axioms Passive.Physical.Layer.Emits
#print axioms Passive.Physical.Layer.Emits.add
#print axioms Passive.Physical.Layer.Emits.mul
#print axioms Passive.Physical.Layer.emitsPole
#print axioms Passive.Physical.Layer.emitsDip
#print axioms Passive.Physical.Layer.rimBound
#print axioms Passive.Physical.Layer.farOutside
#print axioms Passive.Physical.Layer.freeEmits
#print axioms Passive.Physical.Layer.infinityE
#print axioms Passive.Physical.Layer.goFar
#print axioms Passive.Physical.Layer.farCriterion
#print axioms Passive.Physical.Layer.farUniform
#print axioms Passive.Physical.Layer.Radiates
#print axioms Passive.Physical.Layer.Radiates.sommerfeld
#print axioms Passive.Physical.Layer.Radiates.add
#print axioms Passive.Physical.Layer.zeroRad
#print axioms Passive.Physical.Layer.Radiates.sum
#print axioms Passive.Physical.Layer.avgRadiates

-- Passive/PhysDrive.lean
#print axioms Passive.Physical.Layer.rimCont
#print axioms Passive.Physical.Layer.drive
#print axioms Passive.Physical.Layer.driveNorm
#print axioms Passive.Physical.Layer.cap
#print axioms Passive.Physical.Layer.capPos
#print axioms Passive.Physical.Layer.capZero
#print axioms Passive.Physical.Layer.capSmall

-- Passive/PhysRig.lean
#print axioms Passive.Physical.Layer.Rig
#print axioms Passive.Physical.Layer.Rig.Input
#print axioms Passive.Physical.Layer.Rig.input
#print axioms Passive.Physical.Layer.Rig.inputNorm
#print axioms Passive.Physical.Layer.Rig.valNorm
#print axioms Passive.Physical.Layer.Rig.inputBound
#print axioms Passive.Physical.Layer.Rig.zone
#print axioms Passive.Physical.Layer.Rig.Remote
#print axioms Passive.Physical.Layer.Rig.Enclosed
#print axioms Passive.Physical.Layer.Rig.zoneOpen
#print axioms Passive.Physical.Layer.Rig.controls
#print axioms Passive.Physical.Layer.Rig.outsideRim
#print axioms Passive.Physical.Layer.Rig.enclosure
#print axioms Passive.Physical.Layer.Rig.eventuallyZone
#print axioms Passive.Physical.Layer.Rig.disjoint
#print axioms Passive.Physical.Layer.Rig.config
#print axioms Passive.Physical.Layer.Rig.memConfig
#print axioms Passive.Physical.Layer.Rig.exteriorConfig
#print axioms Passive.Physical.Layer.Beam
#print axioms Passive.Physical.Layer.Driver
#print axioms Passive.Physical.Layer.Driver.Cost
#print axioms Passive.Physical.Layer.Driver.residual
#print axioms Passive.Physical.Layer.Driver.Defect
#print axioms Passive.Physical.Layer.Driver.Exact
#print axioms Passive.Physical.Layer.Driver.Realizes
#print axioms Passive.Physical.Layer.Driver.resZero
#print axioms Passive.Physical.Layer.Driver.costBound

-- Passive/PhysRepair.lean
#print axioms Passive.Physical.Layer.Driver.inverse
#print axioms Passive.Physical.Layer.Driver.solve
#print axioms Passive.Physical.Layer.Driver.Cost.mono
#print axioms Passive.Physical.Layer.Driver.Realizes.mono

-- Passive/PhysJoin.lean
#print axioms Passive.Physical.Layer.Gap
#print axioms Passive.Physical.Layer.Gap.inside
#print axioms Passive.Physical.Layer.Gap.beyond
#print axioms Passive.Physical.Layer.Gap.farMem
#print axioms Passive.Physical.Layer.Gap.cut
#print axioms Passive.Physical.Layer.Gap.union
#print axioms Passive.Physical.Layer.Gap.remote
#print axioms Passive.Physical.Layer.Gap.subA
#print axioms Passive.Physical.Layer.Gap.subT
#print axioms Passive.Physical.Layer.Gap.readT
#print axioms Passive.Physical.Layer.Gap.readA
#print axioms Passive.Physical.Layer.Gap.merge
#print axioms Passive.Physical.Layer.Gap.left
#print axioms Passive.Physical.Layer.Gap.right
#print axioms Passive.Physical.Layer.Gap.leftDiff
#print axioms Passive.Physical.Layer.Gap.rightDiff
#print axioms Passive.Physical.Layer.Gap.adjust
#print axioms Passive.Physical.Layer.Gap.readTZero
#print axioms Passive.Physical.Layer.Gap.readAZero
#print axioms Passive.Physical.Layer.Gap.adjustZero
#print axioms Passive.Physical.Layer.Gap.adjustBound
#print axioms Passive.Physical.Layer.Gap.sumLip
#print axioms Passive.Physical.Layer.Gap.combine
#print axioms Passive.Physical.Layer.Gap.combineCost
#print axioms Passive.Physical.Layer.Gap.remaining
#print axioms Passive.Physical.Layer.Gap.combineDefect
#print axioms Passive.Physical.Layer.Gap.combineRealizes
#print axioms Passive.Physical.Layer.Gap.joined

-- Passive/PhysAttain.lean
#print axioms Passive.Physical.Layer.Attain
#print axioms Passive.Physical.Layer.smallChoice
#print axioms Passive.Physical.Layer.joinSlack
#print axioms Passive.Physical.Layer.Attain.add
#print axioms Passive.Physical.Layer.idle
#print axioms Passive.Physical.Layer.idleBeam
#print axioms Passive.Physical.Layer.idleDriver
#print axioms Passive.Physical.Layer.attainZero
#print axioms Passive.Physical.Layer.Attain.copies
#print axioms Passive.Physical.Layer.Weak
#print axioms Passive.Physical.Layer.Reach
#print axioms Passive.Physical.Layer.weakStep
#print axioms Passive.Physical.Layer.Weak.reach
#print axioms Passive.Physical.Layer.reachZero
#print axioms Passive.Physical.Layer.Reach.add
#print axioms Passive.Physical.Layer.Reach.sum
#print axioms Passive.Physical.Layer.Reach.response

-- Passive/PhysAssemble.lean
#print axioms Passive.Physical.Layer.profile_lift
#print axioms Passive.Physical.Layer.assemble

-- Passive/RadialRaw.lean
#print axioms Passive.Physical.RadialKernel.shift
#print axioms Passive.Physical.RadialKernel.rate
#print axioms Passive.Physical.RadialKernel.aux
#print axioms Passive.Physical.RadialKernel.density
#print axioms Passive.Physical.RadialKernel.laplace
#print axioms Passive.Physical.RadialKernel.scaled
#print axioms Passive.Physical.RadialKernel.envelope
#print axioms Passive.Physical.RadialKernel.shift_re
#print axioms Passive.Physical.RadialKernel.shift_im
#print axioms Passive.Physical.RadialKernel.shift_nonzero
#print axioms Passive.Physical.RadialKernel.shift_mem
#print axioms Passive.Physical.RadialKernel.norm_shift_lower
#print axioms Passive.Physical.RadialKernel.norm_shift_upper
#print axioms Passive.Physical.RadialKernel.norm_rate_le
#print axioms Passive.Physical.RadialKernel.norm_aux_le_rpow
#print axioms Passive.Physical.RadialKernel.norm_aux_one_le
#print axioms Passive.Physical.RadialKernel.norm_aux_le
#print axioms Passive.Physical.RadialKernel.norm_density
#print axioms Passive.Physical.RadialKernel.shift_power_bound
#print axioms Passive.Physical.RadialKernel.env_bound
#print axioms Passive.Physical.RadialKernel.integrable_env
#print axioms Passive.Physical.RadialKernel.aux_cont
#print axioms Passive.Physical.RadialKernel.density_meas
#print axioms Passive.Physical.RadialKernel.density_bound
#print axioms Passive.Physical.RadialKernel.density_integrable

-- Passive/RadialODE.lean
#print axioms Passive.Physical.RadialKernel.density_deriv
#print axioms Passive.Physical.RadialKernel.laplace_hasDerivAt
#print axioms Passive.Physical.RadialKernel.laplace_smooth
#print axioms Passive.Physical.RadialKernel.shift_pow_deriv
#print axioms Passive.Physical.RadialKernel.shift_mem_of_k
#print axioms Passive.Physical.RadialKernel.boundary_cont
#print axioms Passive.Physical.RadialKernel.rate_square
#print axioms Passive.Physical.RadialKernel.boundary_deriv
#print axioms Passive.Physical.RadialKernel.laplace_identity
#print axioms Passive.Physical.RadialKernel.lag_derivative
#print axioms Passive.Physical.RadialKernel.lag_ode

-- Passive/RadialAvg.lean
#print axioms Passive.Physical.RadialKernel.avg
#print axioms Passive.Physical.RadialKernel.scaled_meas
#print axioms Passive.Physical.RadialKernel.norm_scaled
#print axioms Passive.Physical.RadialKernel.near_bound
#print axioms Passive.Physical.RadialKernel.far_bound
#print axioms Passive.Physical.RadialKernel.near_avg
#print axioms Passive.Physical.RadialKernel.far_avg
#print axioms Passive.Physical.RadialKernel.avg_near_val
#print axioms Passive.Physical.RadialKernel.avg_far_val

-- Passive/RadialScale.lean
#print axioms Passive.Physical.RadialKernel.cpow_pos_smul
#print axioms Passive.Physical.RadialKernel.aux_rescale
#print axioms Passive.Physical.RadialKernel.avg_rescale
#print axioms Passive.Physical.RadialKernel.density_rescale
#print axioms Passive.Physical.RadialKernel.rescale_far
#print axioms Passive.Physical.RadialKernel.rescale_near
#print axioms Passive.Physical.RadialKernel.cis_cancel
#print axioms Passive.Physical.RadialKernel.cis_zero
#print axioms Passive.Physical.RadialKernel.laplace_near
#print axioms Passive.Physical.RadialKernel.laplace_far

-- Passive/RadialLog.lean
#print axioms Passive.Physical.RadialKernel.sublinear_limit
#print axioms Passive.Physical.RadialKernel.near_log_of_near_deriv

-- Passive/Radial.lean
#print axioms Passive.Physical.RadialKernel.exponent
#print axioms Passive.Physical.RadialKernel.normalize
#print axioms Passive.Physical.RadialKernel.outgoing
#print axioms Passive.Physical.RadialKernel.amplitude
#print axioms Passive.Physical.RadialKernel.exponent_gt
#print axioms Passive.Physical.RadialKernel.gamma_ne
#print axioms Passive.Physical.RadialKernel.normalize_identity
#print axioms Passive.Physical.RadialKernel.amplitude_ne
#print axioms Passive.Physical.RadialKernel.outgoing_deriv
#print axioms Passive.Physical.RadialKernel.outgoing_smooth
#print axioms Passive.Physical.RadialKernel.outgoing_ode
#print axioms Passive.Physical.RadialKernel.outgoing_nearD
#print axioms Passive.Physical.RadialKernel.outgoing_nearHigh
#print axioms Passive.Physical.RadialKernel.outgoing_nearTwo
#print axioms Passive.Physical.RadialKernel.spread_eq
#print axioms Passive.Physical.RadialKernel.outgoing_far
#print axioms Passive.Physical.RadialKernel.outgoing_farD
#print axioms Passive.Physical.RadialKernel.build
#print axioms Passive.Physical.exists_radial

-- Passive/SphereMeasure.lean
#print axioms Passive.Physical.Spherical.Space
#print axioms Passive.Physical.Spherical.Sphere
#print axioms Passive.Physical.Spherical.embed
#print axioms Passive.Physical.Spherical.embed_apply
#print axioms Passive.Physical.Spherical.embed_continuous
#print axioms Passive.Physical.Spherical.norm_embed_sq
#print axioms Passive.Physical.Spherical.norm_embed
#print axioms Passive.Physical.Spherical.inner_embed
#print axioms Passive.Physical.Spherical.sph_unit
#print axioms Passive.Physical.Spherical.asPoint
#print axioms Passive.Physical.Spherical.asPoint_continuous
#print axioms Passive.Physical.Spherical.isoSphere
#print axioms Passive.Physical.Spherical.isoSphere_continuous
#print axioms Passive.Physical.Spherical.raw
#print axioms Passive.Physical.Spherical.raw_invariant
#print axioms Passive.Physical.Spherical.normalized
#print axioms Passive.Physical.Spherical.uniform
#print axioms Passive.Physical.Spherical.uniform_prob
#print axioms Passive.Physical.Spherical.asSphere
#print axioms Passive.Physical.Spherical.asSphere_continuous
#print axioms Passive.Physical.Spherical.compact
#print axioms Passive.Physical.Spherical.reflect
#print axioms Passive.Physical.Spherical.reflect_continuous
#print axioms Passive.Physical.Spherical.reflect_coord
#print axioms Passive.Physical.Spherical.reflect_invariant
#print axioms Passive.Physical.Spherical.integral_reflect

-- Passive/SphereCalculus.lean
#print axioms Passive.Physical.Spherical.cint
#print axioms Passive.Physical.Spherical.hasDeriv_sphere
#print axioms Passive.Physical.Spherical.dot_bound
#print axioms Passive.Physical.Spherical.rad
#print axioms Passive.Physical.Spherical.weight
#print axioms Passive.Physical.Spherical.rad_pos
#print axioms Passive.Physical.Spherical.weight_smooth
#print axioms Passive.Physical.Spherical.weight_deriv
#print axioms Passive.Physical.Spherical.dot_add
#print axioms Passive.Physical.Spherical.dot_sub
#print axioms Passive.Physical.Spherical.dot_reflect
#print axioms Passive.Physical.Spherical.coord_cont
#print axioms Passive.Physical.Spherical.dot_cont
#print axioms Passive.Physical.Spherical.wt_cont

-- Passive/SphereAngular.lean
#print axioms Passive.Physical.Spherical.axis
#print axioms Passive.Physical.Spherical.dot_axis
#print axioms Passive.Physical.Spherical.dot_axis_self
#print axioms Passive.Physical.Spherical.coeff
#print axioms Passive.Physical.Spherical.stepI
#print axioms Passive.Physical.Spherical.stepZ
#print axioms Passive.Physical.Spherical.refl_steps
#print axioms Passive.Physical.Spherical.stepI_zero
#print axioms Passive.Physical.Spherical.stepZ_zero
#print axioms Passive.Physical.Spherical.coeff_deriv
#print axioms Passive.Physical.Spherical.stepI_deriv
#print axioms Passive.Physical.Spherical.stepZ_deriv
#print axioms Passive.Physical.Spherical.testAng
#print axioms Passive.Physical.Spherical.gradZ
#print axioms Passive.Physical.Spherical.testAngD
#print axioms Passive.Physical.Spherical.testAng_deriv
#print axioms Passive.Physical.Spherical.curve
#print axioms Passive.Physical.Spherical.curve_smooth
#print axioms Passive.Physical.Spherical.testAng_integral
#print axioms Passive.Physical.Spherical.ang
#print axioms Passive.Physical.Spherical.sum_ang
#print axioms Passive.Physical.Spherical.testAng_cont
#print axioms Passive.Physical.Spherical.ang_integral

-- Passive/SphereFlux.lean
#print axioms Passive.Physical.Spherical.fluxF
#print axioms Passive.Physical.Spherical.fluxG
#print axioms Passive.Physical.Spherical.derivWt
#print axioms Passive.Physical.Spherical.derivF
#print axioms Passive.Physical.Spherical.derivG
#print axioms Passive.Physical.Spherical.flux_const
#print axioms Passive.Physical.Spherical.integralF
#print axioms Passive.Physical.Spherical.integralG
#print axioms Passive.Physical.Spherical.nonneg
#print axioms Passive.Physical.Spherical.econt
#print axioms Passive.Physical.Spherical.sub_lower
#print axioms Passive.Physical.Spherical.sub_upper
#print axioms Passive.Physical.Spherical.dist_pos
#print axioms Passive.Physical.Spherical.e_sub_sq
#print axioms Passive.Physical.Spherical.direction
#print axioms Passive.Physical.Spherical.rescale

-- Passive/SphereMass.lean
#print axioms Passive.Physical.Spherical.weak
#print axioms Passive.Physical.Spherical.decompP
#print axioms Passive.Physical.Spherical.decompW
#print axioms Passive.Physical.Spherical.inv_mem
#print axioms Passive.Physical.Spherical.flux_integrable
#print axioms Passive.Physical.Spherical.massP
#print axioms Passive.Physical.Spherical.massW
#print axioms Passive.Physical.Spherical.mass_le_one
#print axioms Passive.Physical.Spherical.dist_cont
#print axioms Passive.Physical.Spherical.poisson_cont
#print axioms Passive.Physical.Spherical.weak_cont
#print axioms Passive.Physical.Spherical.weak_nonneg
#print axioms Passive.Physical.Spherical.poisson_nonneg

-- Passive/SphereBoundary.lean
#print axioms Passive.Physical.Spherical.weak_meas
#print axioms Passive.Physical.Spherical.radial_out
#print axioms Passive.Physical.Spherical.boundary_mass
#print axioms Passive.Physical.Spherical.MassBound
#print axioms Passive.Physical.Spherical.weak_bound
#print axioms Passive.Physical.Spherical.poisson_bound

-- Passive/SphereLayer.lean
#print axioms Passive.Physical.Spherical.layer
#print axioms Passive.Physical.Spherical.layer_integrable
#print axioms Passive.Physical.Spherical.layer_tube
#print axioms Passive.Physical.Spherical.layer_limit
#print axioms Passive.Physical.Spherical.sep
#print axioms Passive.Physical.Spherical.amp
#print axioms Passive.Physical.Spherical.sep_cont
#print axioms Passive.Physical.Spherical.sep_self
#print axioms Passive.Physical.Spherical.sep_ne
#print axioms Passive.Physical.Spherical.amp_cont
#print axioms Passive.Physical.Spherical.off_diag_weak
#print axioms Passive.Physical.Spherical.off_diag_poisson

-- Passive/Sphere.lean
#print axioms Passive.Physical.Spherical.error_eq
#print axioms Passive.Physical.Spherical.error_lim
#print axioms Passive.Physical.Spherical.error_continuous
#print axioms Passive.Physical.Spherical.error_le
#print axioms Passive.Physical.Spherical.poisson_lim
#print axioms Passive.Physical.Spherical.trace_lim
#print axioms Passive.Physical.exists_sphere

-- Passive/ProfileBasics.lean
#print axioms Passive.Physical.Beam.spread_pos
#print axioms Passive.Physical.Beam.dot_add
#print axioms Passive.Physical.Beam.dot_sub
#print axioms Passive.Physical.Beam.dot_neg
#print axioms Passive.Physical.Beam.dot_zero
#print axioms Passive.Physical.Beam.dot_smul_right
#print axioms Passive.Physical.Beam.enonneg
#print axioms Passive.Physical.Beam.coor
#print axioms Passive.Physical.Beam.norm_le
#print axioms Passive.Physical.Beam.epos
#print axioms Passive.Physical.Beam.eunit
#print axioms Passive.Physical.Beam.unit_ne
#print axioms Passive.Physical.Beam.escale
#print axioms Passive.Physical.Beam.ray_scale
#print axioms Passive.Physical.Beam.ray_unit
#print axioms Passive.Physical.Beam.ray_recover
#print axioms Passive.Physical.Beam.dot_cont
#print axioms Passive.Physical.Beam.econt
#print axioms Passive.Physical.Beam.ray_cont
#print axioms Passive.Physical.Beam.line_null
#print axioms Passive.Physical.Beam.perp_pos
#print axioms Passive.Physical.Beam.phase_pos
#print axioms Passive.Physical.Beam.unit_launch
#print axioms Passive.Physical.Beam.cis_unit
#print axioms Passive.Physical.Beam.weight
#print axioms Passive.Physical.Beam.wave
#print axioms Passive.Physical.Beam.weight_pos
#print axioms Passive.Physical.Beam.wave_norm
#print axioms Passive.Physical.Beam.weight_cont
#print axioms Passive.Physical.Beam.wave_cont
#print axioms Passive.Physical.Beam.band
#print axioms Passive.Physical.Beam.band_pos
#print axioms Passive.Physical.Beam.band_compact
#print axioms Passive.Physical.Beam.uniform_wave
#print axioms Passive.Physical.Beam.Block
#print axioms Passive.Physical.Beam.Block.full
#print axioms Passive.Physical.Beam.Block.Safe
#print axioms Passive.Physical.Beam.Block.compact
#print axioms Passive.Physical.Beam.Block.dist
#print axioms Passive.Physical.Beam.exists_safe

-- Passive/ProfilePhase.lean
#print axioms Passive.Physical.Beam.tile
#print axioms Passive.Physical.Beam.mem_tile
#print axioms Passive.Physical.Beam.tile_meas
#print axioms Passive.Physical.Beam.tile_null
#print axioms Passive.Physical.Beam.tile_mass
#print axioms Passive.Physical.Beam.tile_finite
#print axioms Passive.Physical.Beam.Block.region
#print axioms Passive.Physical.Beam.Block.sub
#print axioms Passive.Physical.Beam.Block.avg
#print axioms Passive.Physical.Beam.Block.H
#print axioms Passive.Physical.Beam.Block.wave_contOn
#print axioms Passive.Physical.Beam.Block.avg_close
#print axioms Passive.Physical.Beam.tangent
#print axioms Passive.Physical.Beam.turn
#print axioms Passive.Physical.Beam.enorm_deriv
#print axioms Passive.Physical.Beam.ray_deriv
#print axioms Passive.Physical.Beam.turn_range
#print axioms Passive.Physical.Beam.gain
#print axioms Passive.Physical.Beam.damp
#print axioms Passive.Physical.Beam.gain_cont
#print axioms Passive.Physical.Beam.gain_ne
#print axioms Passive.Physical.Beam.damp_le
#print axioms Passive.Physical.Beam.damp_lt
#print axioms Passive.Physical.Beam.step
#print axioms Passive.Physical.Beam.osc
#print axioms Passive.Physical.Beam.ratio
#print axioms Passive.Physical.Beam.step_lim
#print axioms Passive.Physical.Beam.ratio_lim
#print axioms Passive.Physical.Beam.osc_step

-- Passive/ProfileDecay.lean
#print axioms Passive.Physical.Beam.localWave
#print axioms Passive.Physical.Beam.osc_cont
#print axioms Passive.Physical.Beam.localWave_integrable
#print axioms Passive.Physical.Beam.envelope
#print axioms Passive.Physical.Beam.envelope_integrable
#print axioms Passive.Physical.Beam.localWave_bound
#print axioms Passive.Physical.Beam.stepV
#print axioms Passive.Physical.Beam.stepV_lim
#print axioms Passive.Physical.Beam.delta
#print axioms Passive.Physical.Beam.gain_contOn
#print axioms Passive.Physical.Beam.delta_integrable
#print axioms Passive.Physical.Beam.delta_lim
#print axioms Passive.Physical.Beam.delta_bound
#print axioms Passive.Physical.Beam.integral_delta_lim
#print axioms Passive.Physical.Beam.residual
#print axioms Passive.Physical.Beam.residual_cont
#print axioms Passive.Physical.Beam.loss
#print axioms Passive.Physical.Beam.loss_zero
#print axioms Passive.Physical.Beam.loss_succ
#print axioms Passive.Physical.Beam.loss_approx
#print axioms Passive.Physical.Beam.loss_bound
#print axioms Passive.Physical.Beam.residual_small
#print axioms Passive.Physical.Beam.decay_sequence
#print axioms Passive.Physical.Beam.direction_compact
#print axioms Passive.Physical.Beam.decay

-- Passive/ProfileGrid.lean
#print axioms Passive.Physical.Beam.Grid
#print axioms Passive.Physical.Beam.grid_card
#print axioms Passive.Physical.Beam.Block.pitch
#print axioms Passive.Physical.Beam.Block.tag
#print axioms Passive.Physical.Beam.Block.cell
#print axioms Passive.Physical.Beam.pitch_pos
#print axioms Passive.Physical.Beam.pitch_times
#print axioms Passive.Physical.Beam.cell_sub
#print axioms Passive.Physical.Beam.tag_mem
#print axioms Passive.Physical.Beam.cell_dist
#print axioms Passive.Physical.Beam.cell_floor
#print axioms Passive.Physical.Beam.cell_union
#print axioms Passive.Physical.Beam.cells_disjoint
#print axioms Passive.Physical.Beam.subblock
#print axioms Passive.Physical.Beam.subblock_sub
#print axioms Passive.Physical.Beam.avg_cells
#print axioms Passive.Physical.Beam.grid_compare

-- Passive/ProfileRows.lean
#print axioms Passive.Physical.Beam.gap
#print axioms Passive.Physical.Beam.gap_lt
#print axioms Passive.Physical.Beam.gap_pos
#print axioms Passive.Physical.Beam.gap_cast
#print axioms Passive.Physical.Beam.kernel1
#print axioms Passive.Physical.Beam.kernel1_pos
#print axioms Passive.Physical.Beam.kernel1_telescope
#print axioms Passive.Physical.Beam.kernel1_sum
#print axioms Passive.Physical.Beam.gap_range
#print axioms Passive.Physical.Beam.gap_sum
#print axioms Passive.Physical.Beam.tileFactor
#print axioms Passive.Physical.Beam.factor_sum
#print axioms Passive.Physical.Beam.product_sum
#print axioms Passive.Physical.Beam.product_majorant
#print axioms Passive.Physical.Beam.row_sum
#print axioms Passive.Physical.Beam.radius
#print axioms Passive.Physical.Beam.major
#print axioms Passive.Physical.Beam.major_ge
#print axioms Passive.Physical.Beam.radial_gap
#print axioms Passive.Physical.Beam.gap_error
#print axioms Passive.Physical.Beam.pair_estimate
#print axioms Passive.Physical.Beam.radius_pos
#print axioms Passive.Physical.Beam.radius_ratio
#print axioms Passive.Physical.Beam.gridEquiv
#print axioms Passive.Physical.Beam.cloud
#print axioms Passive.Physical.Beam.rowConstant
#print axioms Passive.Physical.Beam.rowConstant_pos
#print axioms Passive.Physical.Beam.cloud_mean
#print axioms Passive.Physical.Beam.cloud_sparse

-- Passive/Profile.lean
#print axioms Passive.Physical.Beam.extra
#print axioms Passive.Physical.Beam.extra_pos
#print axioms Passive.Physical.Beam.unit_angle
#print axioms Passive.Physical.Beam.reach
#print axioms Passive.Physical.Beam.atten
#print axioms Passive.Physical.Beam.atten_bound
#print axioms Passive.Physical.Beam.placed_focus
#print axioms Passive.Physical.Beam.weight_bound
#print axioms Passive.Physical.Beam.point_tolerance
#print axioms Passive.Physical.Beam.point_sample
#print axioms Passive.Physical.Beam.mesh
#print axioms Passive.Physical.Beam.sample
#print axioms Passive.Physical.Beam.construct
#print axioms Passive.Physical.exists_profile

-- Passive/OpticsKernel.lean
#print axioms Passive.Physical.Layer.Optic.mono_cap
#print axioms Passive.Physical.Layer.Optic.mono_lim
#print axioms Passive.Physical.Layer.Optic.cent_lim
#print axioms Passive.Physical.Layer.Optic.dip_lim
#print axioms Passive.Physical.Layer.Optic.scale_mul
#print axioms Passive.Physical.Layer.Optic.scale_smallshift
#print axioms Passive.Physical.Layer.Optic.rim_shift
#print axioms Passive.Physical.Layer.Optic.outside_ev
#print axioms Passive.Physical.Layer.Optic.normalized
#print axioms Passive.Physical.Layer.Optic.dipole
#print axioms Passive.Physical.Layer.Optic.free_lim
#print axioms Passive.Physical.Layer.Optic.joint
#print axioms Passive.Physical.Layer.Optic.shrinking
#print axioms Passive.Physical.Layer.Optic.receding
#print axioms Passive.Physical.Layer.Optic.thresholds
#print axioms Passive.Physical.Layer.Optic.uniform_free
#print axioms Passive.Physical.Layer.Optic.point_bound
#print axioms Passive.Physical.Layer.optics_bound

-- Passive/Optics.lean
#print axioms Passive.Physical.Layer.Optic.pathErr
#print axioms Passive.Physical.Layer.Optic.numer
#print axioms Passive.Physical.Layer.Optic.path_identity
#print axioms Passive.Physical.Layer.Optic.path_bound
#print axioms Passive.Physical.Layer.Optic.receiver_far
#print axioms Passive.Physical.Layer.Optic.receiver_ratio
#print axioms Passive.Physical.Layer.Optic.correction_lim
#print axioms Passive.Physical.Layer.Optic.incidentErr
#print axioms Passive.Physical.Layer.Optic.incident_lim
#print axioms Passive.Physical.Layer.Optic.adjusted
#print axioms Passive.Physical.Layer.Optic.adjusted_lim
#print axioms Passive.Physical.Layer.Optic.uniform_adjusted
#print axioms Passive.Physical.Layer.Optic.phase
#print axioms Passive.Physical.Layer.Optic.phase_norm
#print axioms Passive.Physical.Layer.Optic.phase_mul
#print axioms Passive.Physical.Layer.Optic.amp
#print axioms Passive.Physical.Layer.Optic.amp_mul
#print axioms Passive.Physical.Layer.Optic.focus_eq
#print axioms Passive.Physical.Layer.Optic.focus_norm
#print axioms Passive.Physical.Layer.Optic.adjust_identity
#print axioms Passive.Physical.Layer.Optic.point_focus
#print axioms Passive.Physical.Layer.Optic.avg_add
#print axioms Passive.Physical.Layer.optics_focus

-- Passive/TraceAmplitudes.lean
#print axioms Passive.Physical.Layer.TraceAux.complete
#print axioms Passive.Physical.Layer.TraceAux.complete_cont
#print axioms Passive.Physical.Layer.TraceAux.lead
#print axioms Passive.Physical.Layer.TraceAux.companion
#print axioms Passive.Physical.Layer.TraceAux.remainder
#print axioms Passive.Physical.Layer.TraceAux.lead_cont
#print axioms Passive.Physical.Layer.TraceAux.companion_cont
#print axioms Passive.Physical.Layer.TraceAux.rem_cont
#print axioms Passive.Physical.Layer.TraceAux.lead_zero
#print axioms Passive.Physical.Layer.TraceAux.rem_zero
#print axioms Passive.Physical.Layer.TraceAux.A
#print axioms Passive.Physical.Layer.TraceAux.B
#print axioms Passive.Physical.Layer.TraceAux.A_cont
#print axioms Passive.Physical.Layer.TraceAux.B_cont
#print axioms Passive.Physical.Layer.TraceAux.A_zero
#print axioms Passive.Physical.Layer.TraceAux.B_zero
#print axioms Passive.Physical.Layer.TraceAux.base_nonzero
#print axioms Passive.Physical.Layer.TraceAux.small

-- Passive/TraceGeometry.lean
#print axioms Passive.Physical.Layer.TraceAux.coord
#print axioms Passive.Physical.Layer.TraceAux.coord_rim
#print axioms Passive.Physical.Layer.TraceAux.coord_out
#print axioms Passive.Physical.Layer.TraceAux.coord_lim
#print axioms Passive.Physical.Layer.TraceAux.ext_ne
#print axioms Passive.Physical.Layer.TraceAux.delta_eq
#print axioms Passive.Physical.Layer.TraceAux.delta_len
#print axioms Passive.Physical.Layer.TraceAux.delta_pos
#print axioms Passive.Physical.Layer.TraceAux.delta_ray
#print axioms Passive.Physical.Layer.TraceAux.twice_proj
#print axioms Passive.Physical.Layer.TraceAux.dip_alg
#print axioms Passive.Physical.Layer.TraceAux.unitMode
#print axioms Passive.Physical.Layer.TraceAux.mono_alg
#print axioms Passive.Physical.Layer.TraceAux.correction
#print axioms Passive.Physical.Layer.TraceAux.dip_ident
#print axioms Passive.Physical.Layer.TraceAux.free_ident
#print axioms Passive.Physical.Layer.TraceAux.correction_lim

-- Passive/Trace.lean
#print axioms Passive.Physical.Layer.TraceAux.avg_ident
#print axioms Passive.Physical.Layer.imprint
#print axioms Passive.Physical.Layer.imprint_limit
#print axioms Passive.Physical.Layer.imprint_zero
#print axioms Passive.Physical.Layer.imprint_sub
#print axioms Passive.Physical.Layer.imprint_small

-- Passive/WeakDriver.lean
#print axioms Passive.Physical.Layer.Estimates
#print axioms Passive.Physical.Layer.WeakLayer.major
#print axioms Passive.Physical.Layer.WeakLayer.Control
#print axioms Passive.Physical.Layer.WeakLayer.field
#print axioms Passive.Physical.Layer.WeakLayer.neighbor
#print axioms Passive.Physical.Layer.WeakLayer.edge
#print axioms Passive.Physical.Layer.WeakLayer.neighbor_self
#print axioms Passive.Physical.Layer.WeakLayer.neighbor_other
#print axioms Passive.Physical.Layer.WeakLayer.field_zero
#print axioms Passive.Physical.Layer.WeakLayer.edge_zero
#print axioms Passive.Physical.Layer.WeakLayer.field_limit
#print axioms Passive.Physical.Layer.WeakLayer.beam
#print axioms Passive.Physical.Layer.WeakLayer.major_nonneg
#print axioms Passive.Physical.Layer.WeakLayer.far_dist
#print axioms Passive.Physical.Layer.WeakLayer.major_lim
#print axioms Passive.Physical.Layer.WeakLayer.at_index
#print axioms Passive.Physical.Layer.WeakLayer.field_bound
#print axioms Passive.Physical.Layer.WeakLayer.field_tail
#print axioms Passive.Physical.Layer.WeakLayer.driver

-- Passive/WeakDefect.lean
#print axioms Passive.Physical.Layer.WeakLayer.row
#print axioms Passive.Physical.Layer.WeakLayer.Diagonal
#print axioms Passive.Physical.Layer.WeakLayer.RowFar
#print axioms Passive.Physical.Layer.WeakLayer.neighbor_bound
#print axioms Passive.Physical.Layer.WeakLayer.neighbor_sum
#print axioms Passive.Physical.Layer.WeakLayer.edge_defect

-- Passive/WeakCloud.lean
#print axioms Passive.Physical.Layer.WeakLayer.spacing
#print axioms Passive.Physical.Layer.WeakLayer.coefficient
#print axioms Passive.Physical.Layer.WeakLayer.Wide
#print axioms Passive.Physical.Layer.WeakLayer.wide_of_sparse
#print axioms Passive.Physical.Layer.WeakLayer.seat
#print axioms Passive.Physical.Layer.WeakLayer.rig
#print axioms Passive.Physical.Layer.WeakLayer.remote
#print axioms Passive.Physical.Layer.WeakLayer.inner_geo
#print axioms Passive.Physical.Layer.WeakLayer.edge_geo
#print axioms Passive.Physical.Layer.WeakLayer.row_far
#print axioms Passive.Physical.Layer.WeakLayer.rate
#print axioms Passive.Physical.Layer.WeakLayer.rate_pos
#print axioms Passive.Physical.Layer.WeakLayer.count_pos
#print axioms Passive.Physical.Layer.WeakLayer.power_pos
#print axioms Passive.Physical.Layer.WeakLayer.Scaled
#print axioms Passive.Physical.Layer.WeakLayer.major_scale
#print axioms Passive.Physical.Layer.WeakLayer.major_sum
#print axioms Passive.Physical.Layer.WeakLayer.row_sum
#print axioms Passive.Physical.Layer.WeakLayer.cloud_cost
#print axioms Passive.Physical.Layer.WeakLayer.cloud_defect

-- Passive/WeakFocus.lean
#print axioms Passive.Physical.Layer.WeakLayer.focus_sum
#print axioms Passive.Physical.Layer.WeakLayer.phase
#print axioms Passive.Physical.Layer.WeakLayer.focus_assemble
#print axioms Passive.Physical.Layer.WeakLayer.FocusFit
#print axioms Passive.Physical.Layer.WeakLayer.cloud_realizes

-- Passive/WeakRaw.lean
#print axioms Passive.Physical.Layer.WeakLayer.choose_sample
#print axioms Passive.Physical.Layer.WeakLayer.apply_sample
#print axioms Passive.Physical.Layer.weak_raw

-- Passive/InteriorProbe.lean
#print axioms Passive.Physical.Layer.Interior.flip
#print axioms Passive.Physical.Layer.Interior.flip_apply
#print axioms Passive.Physical.Layer.Interior.dot_ne
#print axioms Passive.Physical.Layer.Interior.flip_dot
#print axioms Passive.Physical.Layer.Interior.flip_flip
#print axioms Passive.Physical.Layer.Interior.flip_unit
#print axioms Passive.Physical.Layer.Interior.flip_vol
#print axioms Passive.Physical.Layer.Interior.multiplier
#print axioms Passive.Physical.Layer.Interior.multiplier_constant
#print axioms Passive.Physical.Layer.Interior.probe
#print axioms Passive.Physical.Layer.Interior.probe_smooth
#print axioms Passive.Physical.Layer.Interior.probe_support
#print axioms Passive.Physical.Layer.Interior.probe_one
#print axioms Passive.Physical.Layer.Interior.probe_compact
#print axioms Passive.Physical.Layer.Interior.probe_nonzero
#print axioms Passive.Physical.Layer.Interior.Probe
#print axioms Passive.Physical.Layer.Interior.axis
#print axioms Passive.Physical.Layer.Interior.exists_probe

-- Passive/Interior.lean
#print axioms Passive.Physical.Layer.Interior.reproduce
#print axioms Passive.Physical.Layer.Interior.mass
#print axioms Passive.Physical.Layer.Interior.choose_eta
#print axioms Passive.Physical.Layer.Interior.packet_bound
#print axioms Passive.Physical.Layer.Interior.packet_estimate
#print axioms Passive.Physical.Layer.Interior.outside_connected
#print axioms Passive.Physical.Layer.Interior.to_packet
#print axioms Passive.Physical.Layer.Interior.control_region
#print axioms Passive.Physical.Layer.interior

-- Passive/Finish.lean
#print axioms Passive.Physical.Layer.Finish.response
#print axioms Passive.Physical.Layer.Finish.total
#print axioms Passive.Physical.Layer.Finish.scattered
#print axioms Passive.Physical.Layer.Finish.exterior_eq
#print axioms Passive.Physical.Layer.Finish.scattered_near
#print axioms Passive.Physical.Layer.Finish.scattered_regular
#print axioms Passive.Physical.Layer.Finish.plane_regular
#print axioms Passive.Physical.Layer.Finish.total_regular
#print axioms Passive.Physical.Layer.Finish.smooth_of_regular
#print axioms Passive.Physical.Layer.Finish.scattered_out
#print axioms Passive.Physical.Layer.Finish.boundary_rim
#print axioms Passive.Physical.Layer.Finish.dirichlet
#print axioms Passive.Physical.Layer.Finish.problem
#print axioms Passive.Physical.Layer.Finish.total_smooth
#print axioms Passive.Physical.Layer.Finish.total_pde
#print axioms Passive.Physical.Layer.Finish.solution
#print axioms Passive.Physical.Layer.Finish.clearance
#print axioms Passive.Physical.Layer.Finish.field_error
#print axioms Passive.Physical.Layer.Finish.output_smooth
#print axioms Passive.Physical.Layer.Finish.output_pde
#print axioms Passive.Physical.Layer.finish_realization

-- Passive/Synthesis.lean
#print axioms Passive.Physical.realize_values
#print axioms Passive.Physical.realization
#print axioms Passive.local_synthesis
#print axioms Passive.analytic_inputs_and_synthesis

namespace FullRegression
variable {n m : ℕ} {k ε b : ℝ} {d : Point n}

/-- Expand the local statement all the way to geometries, the incident
amplitude, both equations, the exterior boundary trace and the actual jets. -/
theorem actual (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (T : HelmholtzTarget n m k) (hε : 0 < ε) (hb : 0 < b) :
    ∃ (C : Configuration n) (U s : Point n → ℂ) (η : ℝ),
      0 < η ∧ η < ε ∧ C.clearance T.carrier b ∧
      (∀ x, U x = planeWave k d x + s x) ∧
      ContDiffOn ℝ 2 U (exterior C) ∧ ContDiffOn ℝ m U (exterior C) ∧
      ContDiffOn ℝ 2 s (exterior C) ∧ HelmholtzEquation k U (exterior C) ∧
      HelmholtzEquation k s (exterior C) ∧ Sommerfeld n k s ∧
      (∀ t ∈ C.balls, ∀ x ∈ t.boundary, U x = 0 ∧ ContinuousWithinAt U (exterior C) x) ∧
      ∀ l : List (Fin n), l.length ≤ m → ∀ x ∈ T.carrier,
        ‖iteratedDirectionalDerivative l U x - iteratedDirectionalDerivative l T.field x‖ < η := by
  obtain ⟨w⟩ := (local_synthesis hn m).2 k hk d hd T (ε/2) b (half_pos hε) hb
  let W := w.witness
  let S := W.solution
  exact ⟨w.problem.configuration,S.total,S.scattered,ε/2,half_pos hε,half_lt_self hε,W.clearance,
    fun x => by rw [S.decomposition,w.fixed_incident.1,w.fixed_incident.2],
    S.total_smooth,W.regularity,S.scattered_smooth,
    (congrArg (fun a => HelmholtzEquation a S.total (exterior w.problem.configuration))
      w.fixed_incident.1).mp S.total_helmholtz,
    (congrArg (fun a => HelmholtzEquation a S.scattered (exterior w.problem.configuration))
      w.fixed_incident.1).mp S.scattered_helmholtz,
    (congrArg (fun a => Sommerfeld n a S.scattered) w.fixed_incident.1).mp S.outgoing,S.sound_soft,fun l hl => W.approximation.2 ⟨l,hl⟩⟩

/-- Cancel the fixed direction inside the intermediate packet. This forces
nonzero scattering for every nonempty carrier at tolerance at most one. -/
theorem quiet (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (T : HelmholtzTarget n m k) (hε : 0 < ε) (h : ε ≤ 1) (hb : 0 < b) :
    ∃ w : SynthesisWitness n m k d T.carrier ⟨fun _ => 0⟩ ε b,
      ¬ Set.EqOn w.witness.solution.scattered (fun _ => 0)
        (exterior w.problem.configuration) := by
  let A : WavePacket n := ⟨1,fun _ => -1,fun _ => d,fun _ => hd⟩
  have hz : A.output k d m = ⟨fun _ => 0⟩ := by simp [WavePacket.output,A]
  have ht := (Physical.realization hn m).realize k hk d hd T A ε b hε hb
  rw [hz] at ht
  obtain ⟨w⟩ := ht
  exact ⟨w,Independent.zero_target_needs_scattering T.carrier_nonempty h w⟩

end FullRegression

#print axioms FullRegression.actual
#print axioms FullRegression.quiet

-- Passive/Shield.lean
#print axioms Passive.Conservation.transition_bound
#print axioms Passive.Conservation.shield
#print axioms Passive.Conservation.shield_range
#print axioms Passive.Conservation.shield_zero
#print axioms Passive.Conservation.shield_near
#print axioms Passive.Conservation.shield_eq
#print axioms Passive.Conservation.shield_c1
#print axioms Passive.Conservation.shield_rate
#print axioms Passive.Conservation.shield_limit

-- Passive/Energy.lean
#print axioms Passive.Conservation.Energy.positive_square
#print axioms Passive.Conservation.Energy.edge_square
#print axioms Passive.Conservation.Energy.component
#print axioms Passive.Conservation.Energy.realPart
#print axioms Passive.Conservation.Energy.flux
#print axioms Passive.Conservation.Energy.square
#print axioms Passive.Conservation.Energy.along
#print axioms Passive.Conservation.Energy.alongConj
#print axioms Passive.Conservation.Energy.alongNorm
#print axioms Passive.Conservation.Energy.alongReal
#print axioms Passive.Conservation.Energy.alongFlux
#print axioms Passive.Conservation.Energy.term
#print axioms Passive.Conservation.Energy.rate
#print axioms Passive.Conservation.Energy.term_deriv
#print axioms Passive.Conservation.Energy.term_lower

-- Passive/Current.lean
#print axioms Passive.Conservation.Free
#print axioms Passive.Conservation.grad
#print axioms Passive.Conservation.current
#print axioms Passive.Conservation.weight
#print axioms Passive.Conservation.vector
#print axioms Passive.Conservation.grad_c1
#print axioms Passive.Conservation.dir_c1
#print axioms Passive.Conservation.vector_at
#print axioms Passive.Conservation.near_zero
#print axioms Passive.Conservation.vector_c1
#print axioms Passive.Conservation.vector_deriv
#print axioms Passive.Conservation.sum_pde
#print axioms Passive.Conservation.divergence
#print axioms Passive.Conservation.divergence_lower

-- Passive/Conservation.lean
#print axioms Passive.Conservation.grad_cont
#print axioms Passive.Conservation.grad_compact
#print axioms Passive.Conservation.grad_zero
#print axioms Passive.Conservation.divergence_integral
#print axioms Passive.Conservation.vector_compact
#print axioms Passive.Conservation.weight_nonneg
#print axioms Passive.Conservation.weight_integrable
#print axioms Passive.Conservation.screened
#print axioms Passive.Conservation.screen_meas
#print axioms Passive.Conservation.screen_bound
#print axioms Passive.Conservation.screen_limit
#print axioms Passive.Conservation.signed_current
#print axioms Passive.Conservation.current_zero

-- Passive/ExteriorCurrent.lean
#print axioms Passive.Conservation.inside_ext
#print axioms Passive.Conservation.outside_cont
#print axioms Passive.Conservation.zero_extension
#print axioms Passive.Conservation.free_extension
#print axioms Passive.Conservation.FlatOff
#print axioms Passive.Conservation.current_off
#print axioms Passive.Conservation.current_congr
#print axioms Passive.Conservation.current_at
#print axioms Passive.Conservation.current_continuous
#print axioms Passive.Conservation.current_compact
#print axioms Passive.Conservation.exterior_current

-- Passive/Closure.lean
#print axioms Passive.Closure.ByPackets
#print axioms Passive.Closure.AtClearance
#print axioms Passive.Closure.restrict
#print axioms Passive.Closure.cover
#print axioms Passive.Closure.realize_packet
#print axioms Passive.Closure.ByPackets.reachable
#print axioms Passive.Closure.cover_exterior
#print axioms Passive.Closure.packet_of_far_witness
#print axioms Passive.Closure.threshold
#print axioms Passive.Closure.uniform_gap
#print axioms Passive.Closure.all_clearances_iff

-- Passive/SphericalMeans.lean
#print axioms Passive.Closure.reflection_value
#print axioms Passive.Closure.average
#print axioms Passive.Closure.wave_cont
#print axioms Passive.Closure.average_eq
#print axioms Passive.Closure.average_cont
#print axioms Passive.Closure.average_zero
#print axioms Passive.Closure.packet_mean
#print axioms Passive.Closure.mean_error
#print axioms Passive.Closure.average_real
#print axioms Passive.Closure.twist
#print axioms Passive.Closure.scaled_twist
#print axioms Passive.Closure.twist_limit
#print axioms Passive.Closure.radial_means

-- Passive/Shell.lean
#print axioms Passive.Closure.deriv_conj
#print axioms Passive.Closure.twist_deriv
#print axioms Passive.Closure.wronskian
#print axioms Passive.Closure.wronskian_deriv
#print axioms Passive.Closure.wronskian_eq
#print axioms Passive.Closure.outgoing_twist
#print axioms Passive.Closure.shell
#print axioms Passive.Closure.shell_compact
#print axioms Passive.Closure.shell_member
#print axioms Passive.Closure.shell_not_packet
#print axioms Passive.Closure.shell_obstruction

-- Passive/RadialCurrent.lean
#print axioms Passive.Conservation.profile
#print axioms Passive.Conservation.cutoff
#print axioms Passive.Conservation.profile_c2
#print axioms Passive.Conservation.cutoff_c2
#print axioms Passive.Conservation.profile_inner
#print axioms Passive.Conservation.profile_outer
#print axioms Passive.Conservation.cutoff_compact
#print axioms Passive.Conservation.cutoff_flat
#print axioms Passive.Conservation.profile_nonpos
#print axioms Passive.Conservation.unit_expansion
#print axioms Passive.Conservation.gradient_cutoff
#print axioms Passive.Conservation.radialFlux
#print axioms Passive.Conservation.radial_sum
#print axioms Passive.Conservation.radial_current
#print axioms Passive.Conservation.profile_changes
#print axioms Passive.Conservation.no_one_sign

-- Passive/LocalControl.lean
#print axioms Passive.Conservation.small_probe
#print axioms Passive.Conservation.outside_ball
#print axioms Passive.Conservation.local_packet
#print axioms Passive.Conservation.interior_control

-- Passive/FluxGap.lean
#print axioms Passive.Conservation.twist_flux
#print axioms Passive.Conservation.constant_flux
#print axioms Passive.Conservation.radial_pole
#print axioms Passive.Conservation.pole_one_sign
#print axioms Passive.Conservation.germ
#print axioms Passive.Conservation.signal
#print axioms Passive.Conservation.signal_germ
#print axioms Passive.Conservation.signal_cont
#print axioms Passive.Conservation.germ_cont
#print axioms Passive.Conservation.germ_close
#print axioms Passive.Conservation.signal_stable
#print axioms Passive.Conservation.shell_value_gap
#print axioms Passive.Conservation.shell_obstruction_all_clearances

-- Passive/ExteriorGeometry.lean
#print axioms Passive.Conservation.Continuation.excise
#print axioms Passive.Conservation.Continuation.physical_annulus
#print axioms Passive.Conservation.Continuation.excise_ball
#print axioms Passive.Conservation.Continuation.exterior_preconnected

-- Passive/RadialMoments.lean
#print axioms Passive.Conservation.Continuation.Admissible
#print axioms Passive.Conservation.Continuation.weight
#print axioms Passive.Conservation.Continuation.primitive
#print axioms Passive.Conservation.Continuation.Admissible.weight_cont
#print axioms Passive.Conservation.Continuation.Admissible.weight_support
#print axioms Passive.Conservation.Continuation.Admissible.weight_compact
#print axioms Passive.Conservation.Continuation.Admissible.primitive_deriv
#print axioms Passive.Conservation.Continuation.Admissible.primitive_smooth
#print axioms Passive.Conservation.Continuation.Admissible.prim
#print axioms Passive.Conservation.Continuation.Admissible.primitive_weight_smooth
#print axioms Passive.Conservation.Continuation.Admissible.primitive_weight_deriv
#print axioms Passive.Conservation.Continuation.conv_diff
#print axioms Passive.Conservation.Continuation.Silent
#print axioms Passive.Conservation.Continuation.Silent.linear
#print axioms Passive.Conservation.Continuation.Silent.const_mul
#print axioms Passive.Conservation.Continuation.Silent.add
#print axioms Passive.Conservation.Continuation.multipliers
#print axioms Passive.Conservation.Continuation.multipliers_separate

-- Passive/WeightedDensity.lean
#print axioms Passive.Conservation.Continuation.transfer
#print axioms Passive.Conservation.Continuation.Silent.real_mul
#print axioms Passive.Conservation.Continuation.Silent.complex_mul
#print axioms Passive.Conservation.Continuation.Silent.norm_sq
#print axioms Passive.Conservation.Continuation.Silent.vanish

-- Passive/ExteriorPropagation.lean
#print axioms Passive.Conservation.Continuation.Admissible.packet
#print axioms Passive.Conservation.Continuation.zero_average
#print axioms Passive.Conservation.Continuation.extend_local
#print axioms Passive.Conservation.Continuation.local_zero
#print axioms Passive.Conservation.Continuation.propagate
#print axioms Passive.Conservation.exterior_propagate

-- Passive/RelData.lean
#print axioms Passive.Conservation.slope
#print axioms Passive.Conservation.pairFlux
#print axioms Passive.Conservation.WaveBound

-- Passive/GreenTest.lean
#print axioms Passive.Conservation.joint
#print axioms Passive.Conservation.pairing
#print axioms Passive.Conservation.product
#print axioms Passive.Conservation.complex_grad_zero
#print axioms Passive.Conservation.product_compact
#print axioms Passive.Conservation.product_diff
#print axioms Passive.Conservation.product_deriv
#print axioms Passive.Conservation.product_off
#print axioms Passive.Conservation.green_identity
#print axioms Passive.Conservation.pairing_sub
#print axioms Passive.Conservation.square
#print axioms Passive.Conservation.square_c1
#print axioms Passive.Conservation.square_compact
#print axioms Passive.Conservation.square_grad
#print axioms Passive.Conservation.atFlux
#print axioms Passive.Conservation.expand_d
#print axioms Passive.Conservation.square_flux
#print axioms Passive.Conservation.zero_flux

-- Passive/FarSlope.lean
#print axioms Passive.Conservation.slope_vanishes
#print axioms Passive.Conservation.slope_nonpositive
#print axioms Passive.Conservation.profile_slope_bound
#print axioms Passive.Conservation.slope_annulus
#print axioms Passive.Conservation.spread_power
#print axioms Passive.Conservation.radial_D_eq
#print axioms Passive.Conservation.pair_flux_current

-- Passive/GreenAnnulus.lean
#print axioms Passive.Conservation.slope_cont
#print axioms Passive.Conservation.atFlux_off
#print axioms Passive.Conservation.atFlux_at
#print axioms Passive.Conservation.atFlux_integrable
#print axioms Passive.Conservation.square_inner
#print axioms Passive.Conservation.square_outer
#print axioms Passive.Conservation.perforated
#print axioms Passive.Conservation.step_dist
#print axioms Passive.Conservation.support_perforated
#print axioms Passive.Conservation.pair_integrable
#print axioms Passive.Conservation.GoodAt
#print axioms Passive.Conservation.flux_decompose

-- Passive/PinMass.lean
#print axioms Passive.Conservation.pin
#print axioms Passive.Conservation.pin_off
#print axioms Passive.Conservation.pin_nonneg
#print axioms Passive.Conservation.pin_cont
#print axioms Passive.Conservation.pin_int
#print axioms Passive.Conservation.mass
#print axioms Passive.Conservation.mass_positive
#print axioms Passive.Conservation.profile_scale
#print axioms Passive.Conservation.profile_deriv_scale
#print axioms Passive.Conservation.pin_scaling
#print axioms Passive.Conservation.pin_mass
#print axioms Passive.Conservation.germPair
#print axioms Passive.Conservation.shell_factor
#print axioms Passive.Conservation.contact

-- Passive/FarTests.lean
#print axioms Passive.Conservation.conjugate_D
#print axioms Passive.Conservation.conjugate_directional
#print axioms Passive.Conservation.conjugate_operator
#print axioms Passive.Conservation.conjugate_regular
#print axioms Passive.Conservation.WaveBound.conj
#print axioms Passive.Conservation.shifted_scale_norm
#print axioms Passive.Conservation.pole_bound
#print axioms Passive.Conservation.conjugate_pole_bound

-- Passive/FarPair.lean
#print axioms Passive.Conservation.flux_deficit
#print axioms Passive.Conservation.amplitude_by_flux
#print axioms Passive.Conservation.bilinear_by_flux
#print axioms Passive.Conservation.annulus_pair_le
#print axioms Passive.Conservation.integral_annulus_le
#print axioms Passive.Conservation.far_pair

-- Passive/PoleValue.lean
#print axioms Passive.Conservation.radial_small
#print axioms Passive.Conservation.distance_punctured
#print axioms Passive.Conservation.pole_radial
#print axioms Passive.Conservation.screenLimits
#print axioms Passive.Conservation.pole_limits
#print axioms Passive.Conservation.screenLimits.conjugate
#print axioms Passive.Conservation.small_term
#print axioms Passive.Conservation.screenLimits.contact
#print axioms Passive.Conservation.pair_representation

-- Passive/OuterFunctional.lean
#print axioms Passive.Conservation.Outer.L
#print axioms Passive.Conservation.Outer.ShellSmooth
#print axioms Passive.Conservation.Outer.twice
#print axioms Passive.Conservation.Outer.D_coordinates
#print axioms Passive.Conservation.Outer.D_bound
#print axioms Passive.Conservation.Outer.kernel
#print axioms Passive.Conservation.Outer.kernel_integrable
#print axioms Passive.Conservation.Outer.pair_bound
#print axioms Passive.Conservation.Outer.L_error
#print axioms Passive.Conservation.Outer.L_uniform
#print axioms Passive.Conservation.Outer.L_scale
#print axioms Passive.Conservation.Outer.L_sum
#print axioms Passive.Conservation.Outer.L_packet_zero

-- Passive/OuterRunge.lean
#print axioms Passive.Conservation.Outer.region_exterior_connected
#print axioms Passive.Conservation.Outer.pole_regular_on
#print axioms Passive.Conservation.Outer.pole_packet
#print axioms Passive.Conservation.Outer.plane_to_pole

-- Passive/FarPlane.lean
#print axioms Passive.Conservation.pole_plane_factor
#print axioms Passive.Conservation.pole_plane_moving
#print axioms Passive.Conservation.pole_plane_error
#print axioms Passive.Conservation.pole_plane_uniform

-- Passive/OuterLimits.lean
#print axioms Passive.Conservation.Outer.L_local
#print axioms Passive.Conservation.Outer.scaledPole
#print axioms Passive.Conservation.Outer.scaledPlane
#print axioms Passive.Conservation.Outer.source_length
#print axioms Passive.Conservation.Outer.negative_unit
#print axioms Passive.Conservation.Outer.L_limits

-- Passive/OuterConclusion.lean
#print axioms Passive.Conservation.Outer.phase_frequent
#print axioms Passive.Conservation.Outer.phase_conjugate
#print axioms Passive.Conservation.Outer.EqualTests
#print axioms Passive.Conservation.Outer.phase_relation
#print axioms Passive.Conservation.Outer.scaled_plane_zero
#print axioms Passive.Conservation.Outer.plane_zero
#print axioms Passive.Conservation.shell_pole_zero

-- Passive/Rellich.lean
#print axioms Passive.Conservation.exterior_vanish
#print axioms Passive.rellichCertificate
#print axioms Passive.exterior_unique
#print axioms Passive.exterior_jets
#print axioms Passive.synthesis_every_solution

-- Passive/Paired.lean
#print axioms Passive.Boundary.Paired
#print axioms Passive.Boundary.shift_onto
#print axioms Passive.Boundary.resolve
#print axioms Passive.Boundary.Paired.add
#print axioms Passive.Boundary.Paired.sum
#print axioms Passive.Boundary.listPair
#print axioms Passive.Boundary.Paired.entry
#print axioms Passive.Boundary.Paired.matrix

-- Passive/DualKernel.lean
#print axioms Passive.Boundary.Kernel
#print axioms Passive.Boundary.flip
#print axioms Passive.Boundary.flip_apply
#print axioms Passive.Boundary.dual
#print axioms Passive.Boundary.dual_comm
#print axioms Passive.Boundary.dual_add
#print axioms Passive.Boundary.dual_add_right
#print axioms Passive.Boundary.dual_sub
#print axioms Passive.Boundary.dual_sub_right
#print axioms Passive.Boundary.dual_bound
#print axioms Passive.Boundary.applyK
#print axioms Passive.Boundary.applyK_eval
#print axioms Passive.Boundary.applyK_sub
#print axioms Passive.Boundary.applyK_diff
#print axioms Passive.Boundary.applyK_bound
#print axioms Passive.Boundary.applyK_dual

-- Passive/KernelRange.lean
#print axioms Passive.Boundary.separate
#print axioms Passive.Boundary.separable_rank
#print axioms Passive.Boundary.applyK_paired
#print axioms Passive.Boundary.symmetric_paired

-- Passive/SelfKernel.lean
#print axioms Passive.Boundary.data
#print axioms Passive.Boundary.never_zero
#print axioms Passive.Boundary.capKernel
#print axioms Passive.Boundary.tail
#print axioms Passive.Boundary.tail_small
#print axioms Passive.Boundary.tail_split
#print axioms Passive.Boundary.cap_diff
#print axioms Passive.Boundary.selfPart
#print axioms Passive.Boundary.self_paired

-- Passive/TraceSpace.lean
#print axioms Passive.Boundary.traces
#print axioms Passive.Boundary.crossKernel
#print axioms Passive.Boundary.correction
#print axioms Passive.Boundary.correction_paired
#print axioms Passive.Boundary.edgeMap
#print axioms Passive.Boundary.edgeMap_paired
#print axioms Passive.Boundary.edgeMap_mem

-- Passive/SingleField.lean
#print axioms Passive.Boundary.away
#print axioms Passive.Boundary.away_open
#print axioms Passive.Boundary.outer_away
#print axioms Passive.Boundary.sep_pos
#print axioms Passive.Boundary.mono
#print axioms Passive.Boundary.mono_family
#print axioms Passive.Boundary.single
#print axioms Passive.Boundary.single_reg
#print axioms Passive.Boundary.single_out
#print axioms Passive.Boundary.single_D
#print axioms Passive.Boundary.single_D_int
#print axioms Passive.Boundary.single_int
#print axioms Passive.Boundary.field
#print axioms Passive.Boundary.field_reg
#print axioms Passive.Boundary.field_out
#print axioms Passive.Boundary.inner
#print axioms Passive.Boundary.inner_open
#print axioms Passive.Boundary.inner_away
#print axioms Passive.Boundary.interior_pole
#print axioms Passive.Boundary.interior_zero

-- Passive/MirrorPoint.lean
#print axioms Passive.Boundary.scale
#print axioms Passive.Boundary.reflect
#print axioms Passive.Boundary.scale_pos
#print axioms Passive.Boundary.scale_lt
#print axioms Passive.Boundary.reflect_len
#print axioms Passive.Boundary.reflect_dist
#print axioms Passive.Boundary.reflect_inside
#print axioms Passive.Boundary.rim_outside
#print axioms Passive.Boundary.away_inner
#print axioms Passive.Boundary.spatial
#print axioms Passive.Boundary.outside_event
#print axioms Passive.Boundary.spatial_id
#print axioms Passive.Boundary.spatial_scale
#print axioms Passive.Boundary.spatial_reflect
#print axioms Passive.Boundary.rim_cont
#print axioms Passive.Boundary.rim_lim
#print axioms Passive.Boundary.reflect_lim
#print axioms Passive.Boundary.spatial_close
#print axioms Passive.Boundary.spatial_ne
#print axioms Passive.Boundary.rim_coord

-- Passive/MirrorValue.lean
#print axioms Passive.Boundary.mirror_bound
#print axioms Passive.Boundary.mirror_limit

-- Passive/AnnihilatorField.lean
#print axioms Passive.Boundary.vanish_at
#print axioms Passive.Boundary.rest
#print axioms Passive.Boundary.rest_eq
#print axioms Passive.Boundary.rest_reg
#print axioms Passive.Boundary.field_zero

-- Passive/MirrorSlope.lean
#print axioms Passive.Boundary.pow_n_split
#print axioms Passive.Boundary.pow_pred_split
#print axioms Passive.Boundary.radial_factor
#print axioms Passive.Boundary.ray_factor
#print axioms Passive.Boundary.slope_eq
#print axioms Passive.Boundary.mirror_poisson
#print axioms Passive.Boundary.mirror_weak
#print axioms Passive.Boundary.slope
#print axioms Passive.Boundary.jump
#print axioms Passive.Boundary.kernel_jump
#print axioms Passive.Boundary.slope_avg
#print axioms Passive.Boundary.slope_int
#print axioms Passive.Boundary.jump_error_eq

-- Passive/JumpLimit.lean
#print axioms Passive.Boundary.amp_diff
#print axioms Passive.Boundary.jump_limit
#print axioms Passive.Boundary.smooth_jump
#print axioms Passive.Boundary.spatial_zone
#print axioms Passive.Boundary.slope_of_sum_zero
#print axioms Passive.Boundary.density_zero

-- Passive/TraceProblem.lean
#print axioms Passive.Boundary.trace_surjective
#print axioms Passive.Boundary.solve_data
#print axioms Passive.Boundary.trace_unique

-- Passive/Dirichlet.lean
#print axioms Passive.Boundary.apart_of_disjoint
#print axioms Passive.Boundary.indexed
#print axioms Passive.Boundary.indexed_mem
#print axioms Passive.Boundary.indexed_zone
#print axioms Passive.Boundary.smooth_existence
#print axioms Passive.exterior_existence
#print axioms Passive.exists_unique_scattering_solution
#print axioms Passive.exterior_smooth

-- Passive/CompactLayer.lean
#print axioms Passive.Cavity.CompactFamily
#print axioms Passive.Cavity.CompactFamily.next
#print axioms Passive.Cavity.CompactFamily.differential
#print axioms Passive.Cavity.CompactFamily.cont
#print axioms Passive.Cavity.layerIntegral
#print axioms Passive.Cavity.integrable_continuous
#print axioms Passive.Cavity.CompactFamily.bound
#print axioms Passive.Cavity.CompactFamily.layerIntegralHas
#print axioms Passive.Cavity.CompactFamily.layerIntegralSmooth
#print axioms Passive.Cavity.CompactFamily.dir
#print axioms Passive.Cavity.CompactFamily.dir_eq
#print axioms Passive.Cavity.CompactFamily.dir2_eq
#print axioms Passive.Cavity.CompactFamily.layerIntegralD
#print axioms Passive.Cavity.CompactFamily.layerIntegralD2
#print axioms Passive.Cavity.CompactFamily.reg
#print axioms Passive.Cavity.CompactFamily.layerIntegralRad
#print axioms Passive.Cavity.CompactFamily.radiates

-- Passive/SourceLayer.lean
#print axioms Passive.Cavity.LayerLaw
#print axioms Passive.Cavity.potential
#print axioms Passive.Cavity.finite_restriction
#print axioms Passive.Cavity.off_compact
#print axioms Passive.Cavity.LayerLaw.applied
#print axioms Passive.Cavity.monopole
#print axioms Passive.Cavity.dipole
#print axioms Passive.Cavity.monopole_law
#print axioms Passive.Cavity.dipole_law
#print axioms Passive.Cavity.basis_sph
#print axioms Passive.Cavity.opposite
#print axioms Passive.Cavity.LayerLaw.integrable

-- Passive/FarEnvelope.lean
#print axioms Passive.Cavity.wt
#print axioms Passive.Cavity.wt_nonneg
#print axioms Passive.Cavity.moving_norm
#print axioms Passive.Cavity.Fast
#print axioms Passive.Cavity.fast_pole
#print axioms Passive.Cavity.weighted_add
#print axioms Passive.Cavity.weighted_mul
#print axioms Passive.Cavity.Fast.add
#print axioms Passive.Cavity.Fast.mul
#print axioms Passive.Cavity.fast_zero
#print axioms Passive.Cavity.Fast.sum
#print axioms Passive.Cavity.uniform_pole
#print axioms Passive.Cavity.fast_avg

-- Passive/RapidFields.lean
#print axioms Passive.Cavity.rapid
#print axioms Passive.Cavity.frameBeam
#print axioms Passive.Cavity.rapid_edge
#print axioms Passive.Cavity.rapid_pole
#print axioms Passive.Cavity.rapid_inside
#print axioms Passive.Cavity.rapid_outside
#print axioms Passive.Cavity.rapid_zero
#print axioms Passive.Cavity.rapid_surjective
#print axioms Passive.Cavity.solve_rapid

-- Passive/BoundedResponse.lean
#print axioms Passive.Cavity.lift_bound
#print axioms Passive.Cavity.lift
#print axioms Passive.Cavity.lift_edge
#print axioms Passive.Cavity.lift_fast
#print axioms Passive.Cavity.lift_eq
#print axioms Passive.Cavity.evaluation
#print axioms Passive.Cavity.pairing_bound
#print axioms Passive.Cavity.edge_zero
#print axioms Passive.Cavity.frame_bound
#print axioms Passive.Cavity.evaluation_bound
#print axioms Passive.Cavity.evaluate
#print axioms Passive.Cavity.evaluate_apply

-- Passive/FixedDriver.lean
#print axioms Passive.Cavity.compact_bound
#print axioms Passive.Cavity.point_decay
#print axioms Passive.Cavity.uniform_decay
#print axioms Passive.Cavity.response_zero
#print axioms Passive.Cavity.response_tail
#print axioms Passive.Cavity.driver
#print axioms Passive.Cavity.driver_exact

-- Passive/DistantFields.lean
#print axioms Passive.Cavity.reach_wave
#print axioms Passive.Cavity.Distant
#print axioms Passive.Cavity.distant_of_packets
#print axioms Passive.Cavity.local_packets
#print axioms Passive.Cavity.local_distant

-- Passive/ArrayCoupling.lean
#print axioms Passive.Cavity.Price
#print axioms Passive.Cavity.price_combined
#print axioms Passive.Cavity.Cancels
#print axioms Passive.Cavity.Fits
#print axioms Passive.Cavity.Near
#print axioms Passive.Cavity.adjust_close
#print axioms Passive.Cavity.raw_close
#print axioms Passive.Cavity.repair_cost
#print axioms Passive.Cavity.repair_close

-- Passive/Coupled.lean
#print axioms Passive.Cavity.Extends
#print axioms Passive.Cavity.gap_keeps
#print axioms Passive.Cavity.gap_clear
#print axioms Passive.Cavity.gap_zone
#print axioms Passive.Cavity.coupled

-- Passive/InnerWitness.lean
#print axioms Passive.Cavity.realize_inner

-- Passive/InnerPacket.lean
#print axioms Passive.Cavity.within
#print axioms Passive.Cavity.within_regular
#print axioms Passive.Cavity.within_smooth
#print axioms Passive.Cavity.packetEdge
#print axioms Passive.Cavity.scattered
#print axioms Passive.Cavity.scat_edge
#print axioms Passive.Cavity.packet_close

-- Passive/PacketControl.lean
#print axioms Passive.Cavity.packet_form
#print axioms Passive.Cavity.inner_packet
#print axioms Passive.Cavity.realize_packet

-- Passive/Filled.lean
#print axioms Passive.Cavity.filled
#print axioms Passive.Cavity.subset_filled
#print axioms Passive.Cavity.same_fill
#print axioms Passive.Cavity.unbounded_component
#print axioms Passive.Cavity.compact_filled
#print axioms Passive.Cavity.connected_filled
#print axioms Passive.Cavity.ball_compact
#print axioms Passive.Cavity.ball_connected
#print axioms Passive.Cavity.inside_or_disjoint

-- Passive/LocalData.lean
#print axioms Passive.Cavity.Permitted
#print axioms Passive.Cavity.rim_on
#print axioms Passive.Cavity.Permitted.fits
#print axioms Passive.Cavity.Local
#print axioms Passive.Cavity.ByLocal
#print axioms Passive.Cavity.ByInner
#print axioms Passive.Cavity.select_inner
#print axioms Passive.Cavity.local_of_actual
#print axioms Passive.Cavity.actual_of_inner
#print axioms Passive.Cavity.local_of_inner

-- Passive/Screened.lean
#print axioms Passive.Cavity.band
#print axioms Passive.Cavity.off_band
#print axioms Passive.Cavity.band_sub
#print axioms Passive.Cavity.band_off
#print axioms Passive.Cavity.charge
#print axioms Passive.Cavity.moment
#print axioms Passive.Cavity.screened
#print axioms Passive.Cavity.part
#print axioms Passive.Cavity.part_eq
#print axioms Passive.Cavity.Supports
#print axioms Passive.Cavity.Supports.finite
#print axioms Passive.Cavity.Supports.charges
#print axioms Passive.Cavity.Supports.moments
#print axioms Passive.Cavity.Supports.component
#print axioms Passive.Cavity.Supports.evaluate
#print axioms Passive.Cavity.Supports.exterior
#print axioms Passive.Cavity.Supports.agree
#print axioms Passive.Cavity.Supports.regular
#print axioms Passive.Cavity.rad_transfer
#print axioms Passive.Cavity.Supports.radiating
#print axioms Passive.Cavity.radiating_mul

-- Passive/InteriorGreen.lean
#print axioms Passive.Cavity.Cut
#print axioms Passive.Cavity.make_cut
#print axioms Passive.Cavity.Cut.near
#print axioms Passive.Cavity.Cut.avoids
#print axioms Passive.Cavity.Cut.supports
#print axioms Passive.Cavity.screen_subset
#print axioms Passive.Cavity.screen_hole
#print axioms Passive.Cavity.screen_annulus
#print axioms Passive.Cavity.screen_green
#print axioms Passive.Cavity.mass_ne
#print axioms Passive.Cavity.classical_regular
#print axioms Passive.Cavity.local_smooth

-- Passive/SplitLocal.lean
#print axioms Passive.Cavity.both_cut
#print axioms Passive.Cavity.screen_compare
#print axioms Passive.Cavity.rigid_compact
#print axioms Passive.Cavity.Permitted.rigid
#print axioms Passive.Cavity.Splits
#print axioms Passive.Cavity.make_beam
#print axioms Passive.Cavity.glue_correction
#print axioms Passive.Cavity.split_local

-- Passive/Cavity.lean
#print axioms Passive.Cavity.scatter_local
#print axioms Passive.Cavity.realize_local
#print axioms Passive.Cavity.inner_iff_local
#print axioms Passive.Cavity.fixed_clearance
#print axioms Passive.Cavity.direction_free

-- Passive/HoleRadius.lean
#print axioms Passive.Cavity.Blocked
#print axioms Passive.Cavity.no_inner
#print axioms Passive.Cavity.free_when_blocked
#print axioms Passive.Cavity.singleBall
#print axioms Passive.Cavity.room_for_ball
#print axioms Passive.Cavity.blocked_iff

-- Original interface definitions and audit examples
#print axioms Regression.e
#print axioms Regression.free
#print axioms Independent.e
#print axioms Passive.Point
#print axioms Passive.dot
#print axioms Passive.euclidean
#print axioms Passive.planeWave
#print axioms Passive.Ball
#print axioms Passive.Ball.carrier
#print axioms Passive.Ball.boundary
#print axioms Passive.Ball.disjoint
#print axioms Passive.Configuration
#print axioms Passive.Configuration.carrier
#print axioms Passive.Configuration.clearance
#print axioms Passive.exterior
#print axioms Passive.SoundSoft
#print axioms Passive.Sommerfeld
#print axioms Passive.Point2
#print axioms Passive.UnitDirection2D
#print axioms Passive.directionalDerivative
#print axioms Passive.secondDirectionalDerivative
#print axioms Passive.laplacian2D
#print axioms Passive.iteratedDirectionalDerivative
#print axioms Passive.HelmholtzEquation2D
#print axioms Passive.laplacian
#print axioms Passive.HelmholtzOperator
#print axioms Passive.HelmholtzEquation
#print axioms Passive.ExternalDirichletProblem
#print axioms Passive.ExternalDirichletProblem.incident
#print axioms Passive.ScatteringSolution
#print axioms Passive.ExternalDirichletExistence
#print axioms Passive.RellichUnique
#print axioms Passive.RellichUniquenessCondition
#print axioms Passive.RellichDifferenceData
#print axioms Passive.RellichDifferenceClosure
#print axioms Passive.JetIndex
#print axioms Passive.JetField
#print axioms Passive.JetField.jet
#print axioms Passive.CmError
#print axioms Passive.FiniteJetSample
#print axioms Passive.FiniteJetError
#print axioms Passive.HelmholtzTarget
#print axioms Passive.HelmholtzTarget2D
#print axioms Passive.HelmholtzTarget.jets
#print axioms Passive.ExteriorSynthesisWitness
#print axioms Passive.SynthesisWitness
#print axioms Passive.LocalSynthesis
#print axioms Passive.WavePacket
#print axioms Passive.WavePacket.output
#print axioms Passive.HerglotzApproximation
#print axioms Passive.PassiveRealization
#print axioms Passive.HelmholtzRunge2D
#print axioms Passive.PassiveExteriorRealizer2D
#print axioms Passive.DiscreteHerglotzTerm2D
#print axioms Passive.discreteHerglotz2D
#print axioms Passive.UniformlyApproximable
#print axioms Passive.LipschitzInvariantObstruction
#print axioms Passive.zeroRealizationObstruction
#print axioms Passive.constantField2D

-- Passive/ShellTest.lean
#print axioms Passive.Sharp.L_anti
#print axioms Passive.Sharp.screened_L
#print axioms Passive.Sharp.square_one
#print axioms Passive.Sharp.band_square
#print axioms Passive.Sharp.packet_square
#print axioms Passive.Sharp.limit_square
#print axioms Passive.Sharp.through_shell

-- Passive/ExactShell.lean
#print axioms Passive.Sharp.all_space_vanish
#print axioms Passive.Sharp.no_entire
#print axioms Passive.Sharp.no_packet_match
#print axioms Passive.Sharp.exact_shell_gap
#print axioms Passive.Sharp.unitObstacle
#print axioms Passive.Sharp.beyond_unit
#print axioms Passive.Sharp.strict_value_gap
#print axioms Passive.Sharp.one_ball_shell

-- Passive/TurningPoint.lean
#print axioms Passive.Sharp.mvt
#print axioms Passive.Sharp.increase
#print axioms Passive.Sharp.before_zero
#print axioms Passive.Sharp.positive_slope

-- Passive/Standing.lean
#print axioms Passive.Sharp.combo
#print axioms Passive.Sharp.combo_eval
#print axioms Passive.Sharp.combo_zero
#print axioms Passive.Sharp.combo_slope
#print axioms Passive.Sharp.combo_regular
#print axioms Passive.Sharp.derivative_weighted
#print axioms Passive.Sharp.combo_pos
#print axioms Passive.Sharp.standing
#print axioms Passive.Sharp.standing_regular
#print axioms Passive.Sharp.standing_local
#print axioms Passive.Sharp.standing_positive

-- Passive/Minimum.lean
#print axioms Passive.Sharp.convex_at_min
#print axioms Passive.Sharp.along
#print axioms Passive.Sharp.minimum_lap

-- Passive/PositiveFill.lean
#print axioms Passive.Sharp.direction_diff
#print axioms Passive.Sharp.first_sub
#print axioms Passive.Sharp.op_sub
#print axioms Passive.Sharp.thick_at
#print axioms Passive.Sharp.margin
#print axioms Passive.Sharp.positive_inside
#print axioms Passive.Sharp.low_freq

-- Passive/Dilation.lean
#print axioms Passive.Sharp.enlarge
#print axioms Passive.Sharp.enlarge_add
#print axioms Passive.Sharp.enlarge_diff
#print axioms Passive.Sharp.enlarge_first
#print axioms Passive.Sharp.enlarge_second
#print axioms Passive.Sharp.enlarge_pde
#print axioms Passive.Sharp.enlarge_sign
#print axioms Passive.Sharp.no_growth

-- Passive/FirstJetGap.lean
#print axioms Passive.Sharp.off_coordinates
#print axioms Passive.Sharp.off_bound
#print axioms Passive.Sharp.positive_of_near
#print axioms Passive.Sharp.growth_gap

-- Passive/SharpThreshold.lean
#print axioms Passive.Sharp.Distinguishes
#print axioms Passive.Sharp.Distinguishes.gap
#print axioms Passive.Sharp.Distinguishes.actual
#print axioms Passive.Sharp.standing_witness
#print axioms Passive.Sharp.standing_real
#print axioms Passive.Sharp.any_room_real
#print axioms Passive.Sharp.any_room
#print axioms Passive.Sharp.Same
#print axioms Passive.Sharp.low_frequency_iff
#print axioms Passive.Sharp.universal_iff
#print axioms Passive.Sharp.sharp_threshold

-- Passive/PhysicalGap.lean
#print axioms Passive.Sharp.through_fill
#print axioms Passive.Sharp.first_error
#print axioms Passive.Sharp.Distinguishes.experiment
#print axioms Passive.Sharp.no_inner_field
#print axioms Passive.Sharp.physical_gap

-- Passive/MovingOrigin.lean
#print axioms Passive.Move.dir_shift
#print axioms Passive.Move.reg_shift
#print axioms Passive.Move.weighted_near
#print axioms Passive.Move.weighted_grad
#print axioms Passive.Move.goes_sub
#print axioms Passive.Move.ratio_sub
#print axioms Passive.Move.ray_diff
#print axioms Passive.Move.expand
#print axioms Passive.Move.direction_error
#print axioms Passive.Move.radiation_shift

-- Passive/MovingBalls.lean
#print axioms Passive.Move.shift
#print axioms Passive.Move.shift_zone
#print axioms Passive.Move.shift_rim
#print axioms Passive.Move.shift_remote
#print axioms Passive.Move.shift_inside
#print axioms Passive.Move.wave_sum
#print axioms Passive.Move.shift_input
#print axioms Passive.Move.shift_response
#print axioms Passive.Move.shift_incident

-- Passive/Movable.lean
#print axioms Passive.Move.Movable
#print axioms Passive.Move.on_compact
#print axioms Passive.Move.close_pair
#print axioms Passive.Move.shift_movable
#print axioms Passive.Move.Movable.uniform

-- Passive/SplitArrays.lean
#print axioms Passive.Move.LowTail
#print axioms Passive.Move.Splittable
#print axioms Passive.Move.split_bound
#print axioms Passive.Move.Splittable.decompose
#print axioms Passive.Move.Splittable.tail
#print axioms Passive.Move.Family
#print axioms Passive.Move.union_box
#print axioms Passive.Move.union_tail

-- Passive/MovingUnion.lean
#print axioms Passive.Move.edge_add
#print axioms Passive.Move.covers
#print axioms Passive.Move.movable_union
#print axioms Passive.Move.Family.join
#print axioms Passive.Move.shift_family

-- Passive/PrescribedScale.lean
#print axioms Passive.Equal.choose_scale
#print axioms Passive.Equal.stretch_pair
#print axioms Passive.Equal.window
#print axioms Passive.Equal.window_mean
#print axioms Passive.Equal.window_sparse
#print axioms Passive.Equal.prescribed_sample

-- Passive/BallSpacing.lean
#print axioms Passive.Equal.Common
#print axioms Passive.Equal.Spaced
#print axioms Passive.Equal.Spaced.mono
#print axioms Passive.Equal.cross_gap
#print axioms Passive.Equal.spaced_union

-- Passive/OutsideScreen.lean
#print axioms Passive.Size.square_out
#print axioms Passive.Size.square_cut
#print axioms Passive.Size.outside_screen

-- Passive/TestExtension.lean
#print axioms Passive.Size.regionCompact
#print axioms Passive.Size.Window
#print axioms Passive.Size.Test
#print axioms Passive.Size.testSpace
#print axioms Passive.Size.Test.shell_ok
#print axioms Passive.Size.L_plus
#print axioms Passive.Size.same_test
#print axioms Passive.Size.test_extension

-- Passive/AngularMultiplier.lean
#print axioms Passive.Size.phaseMap
#print axioms Passive.Size.phase_law
#print axioms Passive.Size.phaseLin
#print axioms Passive.Size.plane
#print axioms Passive.Size.plane_analytic
#print axioms Passive.Size.euclidean_analytic
#print axioms Passive.Size.ray_analytic
#print axioms Passive.Size.norm_ray
#print axioms Passive.Size.multiplier_analytic
#print axioms Passive.Size.ray_unit
#print axioms Passive.Size.near_nonzero

-- Passive/BallSignal.lean
#print axioms Passive.Size.Sensor
#print axioms Passive.Size.never_quiet
#print axioms Passive.Size.sensor_exists

-- Passive/SignalProfile.lean
#print axioms Passive.Size.view
#print axioms Passive.Size.cloud_continuous
#print axioms Passive.Size.profile_continuous
#print axioms Passive.Size.eval_delta
#print axioms Passive.Size.view_eval
#print axioms Passive.Size.view_wave
#print axioms Passive.Size.view_decay
#print axioms Passive.Size.near_wave
#print axioms Passive.Size.screenedProfile
#print axioms Passive.Size.screened_decay
#print axioms Passive.Size.subtract_bound
#print axioms Passive.Size.screen_target

-- Passive/ScaledPole.lean
#print axioms Passive.Size.pole_window
#print axioms Passive.Size.multiplier
#print axioms Passive.Size.size_bound
#print axioms Passive.Size.size_identity
#print axioms Passive.Size.focus_cont
#print axioms Passive.Size.focus_approx

-- Passive/SensorCloud.lean
#print axioms Passive.Size.pole_recip
#print axioms Passive.Size.Sensor.approx
#print axioms Passive.Size.Calibrated
#print axioms Passive.Size.sensor_sum
#print axioms Passive.Size.mean_view
#print axioms Passive.Size.read_mean
#print axioms Passive.Size.cloudResponse
#print axioms Passive.Size.optical

-- Passive/SoloTrial.lean
#print axioms Passive.Size.solo
#print axioms Passive.Size.field
#print axioms Passive.Size.interaction
#print axioms Passive.Size.margin
#print axioms Passive.Size.interaction_zero
#print axioms Passive.Size.interaction_other
#print axioms Passive.Size.margin_zero
#print axioms Passive.Size.field_trace
#print axioms Passive.Size.trial

-- Passive/SoloControl.lean
#print axioms Passive.Size.refBall
#print axioms Passive.Size.ref_shift
#print axioms Passive.Size.solo_shift
#print axioms Passive.Size.signal_shift
#print axioms Passive.Size.bound
#print axioms Passive.Size.Control
#print axioms Passive.Size.control_exists

-- Passive/IndependentBalls.lean
#print axioms Passive.Size.control_entry
#print axioms Passive.Size.field_bound
#print axioms Passive.Size.field_tail
#print axioms Passive.Size.independent
#print axioms Passive.Size.cross
#print axioms Passive.Size.interaction_bound
#print axioms Passive.Size.independent_defect

-- Passive/SizeArray.lean
#print axioms Passive.Size.assembly
#print axioms Passive.Size.assembly_remote
#print axioms Passive.Size.surface_geo
#print axioms Passive.Size.assembly_spaced
#print axioms Passive.Size.costRate
#print axioms Passive.Size.costRate_pos
#print axioms Passive.Size.scale_bound
#print axioms Passive.Size.bound_sum
#print axioms Passive.Size.cross_sum
#print axioms Passive.Size.array_cost
#print axioms Passive.Size.array_defect
#print axioms Passive.Size.array_field

-- Passive/RigidLayer.lean
#print axioms Passive.Size.Weak
#print axioms Passive.Size.calibrate
#print axioms Passive.Size.rigid_layer

-- Passive/SizeBudget.lean
#print axioms Passive.Size.Budget
#print axioms Passive.Size.Budget.add
#print axioms Passive.Size.idle_budget
#print axioms Passive.Size.Budget.copies
#print axioms Passive.Size.Achievable
#print axioms Passive.Size.weak_step
#print axioms Passive.Size.Weak.reach
#print axioms Passive.Size.zero_achievable
#print axioms Passive.Size.Achievable.add
#print axioms Passive.Size.Achievable.sum

-- Passive/SizeRemote.lean
#print axioms Passive.Size.lift_plane
#print axioms Passive.Size.approximate_sum
#print axioms Passive.Size.RemoteCommon
#print axioms Passive.Size.remote_of_packets

-- Passive/FamilyBudget.lean
#print axioms Passive.Move.FamilyBudget
#print axioms Passive.Move.FamilyBudget.add

-- Passive/MovingProfile.lean
#print axioms Passive.Move.carry
#print axioms Passive.Move.translate_space
#print axioms Passive.Move.transfer
#print axioms Passive.Move.Mobile
#print axioms Passive.Move.carry_mobile
#print axioms Passive.Move.mobile_const
#print axioms Passive.Move.Mobile.add
#print axioms Passive.Move.Mobile.sum

-- Passive/AddBalls.lean
#print axioms Passive.Move.one_more
#print axioms Passive.Move.Mobile.pad

-- Passive/PhaseControl.lean
#print axioms Passive.Move.pilot
#print axioms Passive.Move.offset
#print axioms Passive.Move.relative_phase
#print axioms Passive.Move.Approx
#print axioms Passive.Move.phase_approx
#print axioms Passive.Move.two_phases
#print axioms Passive.Move.Approx.add
#print axioms Passive.Move.scaled_wave
#print axioms Passive.Move.Approx.sum
#print axioms Passive.Move.scaled_packet

-- Passive/FamilyRunge.lean
#print axioms Passive.Move.Nearby
#print axioms Passive.Move.Approx.mono
#print axioms Passive.Move.Nearby.add
#print axioms Passive.Move.Nearby.zero
#print axioms Passive.Move.Nearby.sum
#print axioms Passive.Move.Nearby.scaled

-- Passive/CompatibleJets.lean
#print axioms Passive.Move.Observations
#print axioms Passive.Move.sample
#print axioms Passive.Move.sample_at
#print axioms Passive.Move.sample_le
#print axioms Passive.Move.iter_reg
#print axioms Passive.Move.iter_add
#print axioms Passive.Move.iter_mul
#print axioms Passive.Move.Germ
#print axioms Passive.Move.Germ.at_point
#print axioms Passive.Move.Germ.add
#print axioms Passive.Move.Germ.mul
#print axioms Passive.Move.germ_zero
#print axioms Passive.Move.sample_add
#print axioms Passive.Move.sample_mul
#print axioms Passive.Move.sample_zero
#print axioms Passive.Move.space

-- Passive/Variation.lean
#print axioms Passive.Move.Shape
#print axioms Passive.Move.Variation
#print axioms Passive.Move.Variation.germ
#print axioms Passive.Move.Variation.zero
#print axioms Passive.Move.Variation.add
#print axioms Passive.Move.Variation.mul
#print axioms Passive.Move.Variation.fixed
#print axioms Passive.Move.Variation.sum
#print axioms Passive.Move.germ_sum
#print axioms Passive.Move.sample_sum

-- Passive/SampleSection.lean
#print axioms Passive.Move.vary_samples
#print axioms Passive.Move.control
#print axioms Passive.Move.collar
#print axioms Passive.Move.Variation.near_zero

-- Passive/EqualCoupling.lean
#print axioms Passive.Equal.Adds
#print axioms Passive.Equal.adds_union
#print axioms Passive.Equal.common_coupling

-- Passive/CommonSynthesis.lean
#print axioms Passive.Equal.SameRadius
#print axioms Passive.Equal.Separated
#print axioms Passive.Equal.Spaced.separated
#print axioms Passive.Equal.Common.to_config
#print axioms Passive.Equal.packet
#print axioms Passive.Equal.Prescribed
#print axioms Passive.Equal.by_packets
#print axioms Passive.Equal.Prescribed.all_clearances
#print axioms Passive.Equal.packet_iff
#print axioms Passive.Equal.target
#print axioms Passive.Equal.Prescribed.every
#print axioms Passive.Equal.equal_radius_synthesis
#print axioms Passive.Equal.Prescribed.independent

-- Passive/CommonAdditions.lean
#print axioms Passive.Equal.with_inner
#print axioms Passive.Equal.from_local
#print axioms Passive.Equal.common_additions

-- Passive/Experiments.lean
#print axioms Passive.Move.Geometry
#print axioms Passive.Move.Actual
#print axioms Passive.Move.actual_driver
#print axioms Passive.Move.Actual.germ
#print axioms Passive.Move.continuous_samples
#print axioms Passive.Move.drop_input
#print axioms Passive.Move.physical_family

-- Passive/BFBrouwer.lean
#print axioms Passive.Brouwer.fixed_point

-- Passive/ExactSamples.lean
#print axioms Passive.Move.hit
#print axioms Passive.Move.Interpolation
#print axioms Passive.Move.interpolate
#print axioms Passive.Move.interpolate_classical
#print axioms Passive.Move.interpolate_target

-- Passive/PointSamples.lean
#print axioms Passive.Move.finite_shape
#print axioms Passive.Move.join_germs
#print axioms Passive.Move.finite_domain
#print axioms Passive.Move.ExactAt
#print axioms Passive.Move.interpolate_germs
#print axioms Passive.Move.interpolate_values

-- Passive/FirstSamples.lean
#print axioms Passive.Move.mode
#print axioms Passive.Move.mode_ok
#print axioms Passive.Move.dipole
#print axioms Passive.Move.first_data
#print axioms Passive.Move.interpolate_first

-- Passive/TranslatedShell.lean
#print axioms Passive.Move.around
#print axioms Passive.Move.shift_packet
#print axioms Passive.Move.any_center
#print axioms Passive.Move.any_center_limits
