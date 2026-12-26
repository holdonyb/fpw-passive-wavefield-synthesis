import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Topology.MetricSpace.Basic

/-!
# A mechanically checked core for passive local wavefield synthesis

This file formalizes the definitions and logical composition layer.  The
analytic facts about Helmholtz equations, layer potentials, invertibility and
capacity remain explicit hypotheses. The code supplies no implicit PDE assumptions.
-/

noncomputable section

namespace Passive

variable {n m : ℕ}

abbrev Point (n : ℕ) := Fin n → ℝ

def dot (x y : Point n) : ℝ := ∑ i, x i * y i

/-- The coordinate product type is convenient for differentiation. All physical
distances and the radial derivative below use the Euclidean length explicitly. -/
def euclidean (x : Point n) : ℝ := Real.sqrt (dot x x)

theorem euclidean_sq (x : Point n) : euclidean x ^ 2 = dot x x := by
  apply Real.sq_sqrt
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

def planeWave (k : ℝ) (d x : Point n) : ℂ :=
  Complex.exp (Complex.I * (k * dot d x : ℂ))

structure Ball (n : ℕ) where
  center : Point n
  radius : ℝ
  radius_pos : 0 < radius

def Ball.carrier (b : Ball n) : Set (Point n) :=
  {x | euclidean (x - b.center) ≤ b.radius}

def Ball.boundary (b : Ball n) : Set (Point n) :=
  {x | euclidean (x - b.center) = b.radius}

def Ball.disjoint (a b : Ball n) : Prop :=
  Disjoint a.carrier b.carrier

structure Configuration (n : ℕ) where
  balls : List (Ball n)
  pairwise_disjoint : balls.Pairwise Ball.disjoint

def Configuration.carrier (c : Configuration n) : Set (Point n) :=
  ⋃ b ∈ c.balls, b.carrier

def Configuration.clearance (c : Configuration n) (K : Set (Point n))
    (b₀ : ℝ) : Prop :=
  0 < b₀ ∧ ∀ b ∈ c.balls, ∀ x ∈ K, b₀ < euclidean (x - b.center) - b.radius

def exterior (c : Configuration n) : Set (Point n) :=
  c.carrierᶜ

def SoundSoft (c : Configuration n) (u : Point n → ℂ) : Prop :=
  ∀ b ∈ c.balls, ∀ x ∈ b.boundary,
    u x = 0 ∧ ContinuousWithinAt u (exterior c) x

def Sommerfeld (n : ℕ) (k : ℝ) (s : Point n → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ R : ℝ, 0 < R ∧
      ∀ x : Point n, R ≤ euclidean x →
        ‖((((euclidean x : ℝ) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)) *
          (fderiv ℝ s x ((euclidean x : ℝ)⁻¹ • x) -
            Complex.I * (k : ℂ) * s x)‖ < ε

abbrev Point2 := Point 2

def UnitDirection2D (d : Point2) : Prop := dot d d = 1

def directionalDerivative (i : Fin n) (u : Point n → ℂ) : Point n → ℂ :=
  fun x => fderiv ℝ u x (Pi.single i 1)

def secondDirectionalDerivative (i : Fin n) (u : Point n → ℂ) :
    Point n → ℂ :=
  directionalDerivative i (directionalDerivative i u)

def laplacian2D (u : Point2 → ℂ) : Point2 → ℂ :=
  fun x => secondDirectionalDerivative 0 u x +
    secondDirectionalDerivative 1 u x

def iteratedDirectionalDerivative (l : List (Fin n)) (u : Point n → ℂ) :
    Point n → ℂ :=
  l.foldr (fun i g => directionalDerivative i g) u

def HelmholtzEquation2D (k : ℝ) (u : Point2 → ℂ) (Ω : Set Point2) : Prop :=
  ∀ x ∈ Ω, laplacian2D u x + (k : ℂ) ^ 2 * u x = 0

def laplacian (u : Point n → ℂ) : Point n → ℂ :=
  fun x => ∑ i, secondDirectionalDerivative i u x

def HelmholtzOperator (k : ℝ) (u : Point n → ℂ) : Point n → ℂ :=
  fun x => laplacian u x + (k : ℂ) ^ 2 * u x

def HelmholtzEquation (k : ℝ) (u : Point n → ℂ) (Ω : Set (Point n)) : Prop :=
  ∀ x ∈ Ω, HelmholtzOperator k u x = 0

theorem laplacian2D_eq_laplacian (u : Point2 → ℂ) :
    laplacian2D u = laplacian u := by
  funext x
  simp [laplacian2D, laplacian, Fin.sum_univ_two]

theorem helmholtzEquation2D_iff
    (k : ℝ) (u : Point2 → ℂ) (Ω : Set Point2) :
    HelmholtzEquation2D k u Ω ↔ HelmholtzEquation k u Ω := by
  constructor <;> intro h x hx
  · simpa [HelmholtzOperator, laplacian2D_eq_laplacian] using h x hx
  · simpa [HelmholtzOperator, laplacian2D_eq_laplacian] using h x hx

theorem planeWave_contDiff_order (m : ℕ) (k : ℝ) (d : Point n) :
    ContDiff ℝ m (planeWave k d) := by
  unfold planeWave
  apply Complex.contDiff_exp.comp
  have hdot : ContDiff ℝ m (fun x : Point n => dot d x) := by
    unfold dot
    fun_prop
  have hdotC : ContDiff ℝ m (fun x : Point n => (dot d x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hdot
  have hk : ContDiff ℝ m (fun _ : Point n => (k : ℂ)) := contDiff_const
  have hI : ContDiff ℝ m (fun _ : Point n => (Complex.I : ℂ)) := contDiff_const
  have hmul : ContDiff ℝ m (fun x : Point n => (k : ℂ) * (dot d x : ℂ)) :=
    hk.mul hdotC
  have hfull : ContDiff ℝ m
      (fun x : Point n => Complex.I * ((k : ℂ) * (dot d x : ℂ))) :=
    hI.mul hmul
  exact hfull

theorem planeWave_contDiff (k : ℝ) (d : Point n) :
    ContDiff ℝ 2 (planeWave k d) := planeWave_contDiff_order 2 k d

theorem hasFDerivAt_dot {n : ℕ} (d : Point n) (x : Point n) :
    HasFDerivAt (dot d)
      (∑ i, (d i) • (ContinuousLinearMap.proj i : Point n →L[ℝ] ℝ)) x := by
  unfold dot
  apply HasFDerivAt.fun_sum
  intro i hi
  simpa [smul_eq_mul] using (hasFDerivAt_apply i x).const_mul (d i)

theorem hasFDerivAt_planeWave {n : ℕ} (k : ℝ) (d : Point n) (x : Point n) :
    HasFDerivAt (planeWave k d)
      (Complex.exp (Complex.I * (k * dot d x : ℂ)) •
        (Complex.I • ((k : ℂ) •
          (Complex.ofRealCLM.comp
            (∑ i, (d i) • (ContinuousLinearMap.proj i : Point n →L[ℝ] ℝ))))) ) x := by
  unfold planeWave
  apply HasFDerivAt.cexp
  have hdot := hasFDerivAt_dot d x
  have hdotC := Complex.ofRealCLM.hasFDerivAt.comp x hdot
  have hmulK := hdotC.const_mul (k : ℂ)
  have hmulI := hmulK.const_mul Complex.I
  simpa [smul_smul, mul_assoc] using hmulI

theorem directionalDerivative_planeWave {n : ℕ} (k : ℝ) (d : Point n)
    (i : Fin n) (x : Point n) :
    directionalDerivative i (planeWave k d) x =
      (Complex.I * (k : ℂ) * (d i)) * planeWave k d x := by
  unfold directionalDerivative
  rw [(hasFDerivAt_planeWave k d x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply]
  have hsum :
      (∑ j, (d j) • (ContinuousLinearMap.proj j : Point n →L[ℝ] ℝ))
        (Pi.single i 1) = d i := by
    classical
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi
      simp at hi
  rw [hsum]
  simp [planeWave, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm]

theorem secondDirectionalDerivative_planeWave {n : ℕ} (k : ℝ) (d : Point n)
    (i : Fin n) (x : Point n) :
    secondDirectionalDerivative i (planeWave k d) x =
      ((Complex.I * (k : ℂ) * (d i)) ^ 2) * planeWave k d x := by
  have hfirst : directionalDerivative i (planeWave k d) =
      fun y => (Complex.I * (k : ℂ) * (d i)) * planeWave k d y := by
    funext y
    exact directionalDerivative_planeWave k d i y
  unfold secondDirectionalDerivative
  rw [hfirst]
  unfold directionalDerivative
  have hderiv := (hasFDerivAt_planeWave k d x).const_mul
    (Complex.I * (k : ℂ) * (d i))
  rw [hderiv.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply]
  have hsum :
      (∑ j, (d j) • (ContinuousLinearMap.proj j : Point n →L[ℝ] ℝ))
        (Pi.single i 1) = d i := by
    classical
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi
      simp at hi
  rw [hsum]
  simp [planeWave, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm, pow_two]

theorem laplacian_planeWave {n : ℕ} (k : ℝ) (d : Point n) :
    laplacian (planeWave k d) =
      fun x => -(k : ℂ) ^ 2 * (dot d d : ℂ) * planeWave k d x := by
  funext x
  simp only [laplacian, secondDirectionalDerivative_planeWave]
  rw [← Finset.sum_mul]
  congr 1
  rw [show (dot d d : ℂ) =
      ∑ i, ((d i * d i : ℝ) : ℂ) by
        simp [dot, Complex.ofReal_sum]]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  calc
    (Complex.I * (k : ℂ) * (d i : ℂ)) ^ 2 =
        (Complex.I * Complex.I) * (k : ℂ) ^ 2 * (d i : ℂ) ^ 2 := by ring
    _ = -(k : ℂ) ^ 2 * ((d i : ℂ) * (d i : ℂ)) := by
      rw [Complex.I_mul_I]
      ring

theorem helmholtzEquation_planeWave {n : ℕ} (k : ℝ) (d : Point n)
    (hunit : dot d d = 1) :
    HelmholtzEquation k (planeWave k d) Set.univ := by
  intro x hx
  rw [HelmholtzOperator, laplacian_planeWave]
  rw [hunit]
  norm_num

theorem helmholtzEquation_planeWave2D (k : ℝ) (d : Point2)
    (hdir : UnitDirection2D d) :
    HelmholtzEquation2D k (planeWave k d) Set.univ := by
  rw [helmholtzEquation2D_iff]
  exact helmholtzEquation_planeWave k d hdir

structure ExternalDirichletProblem (n : ℕ) where
  k : ℝ
  direction : Point n
  configuration : Configuration n
  frequency_pos : 0 < k
  direction_unit : dot direction direction = 1

def ExternalDirichletProblem.incident
    {n : ℕ} (P : ExternalDirichletProblem n) : Point n → ℂ :=
  planeWave P.k P.direction

theorem externalDirichletProblem_incident_helmholtz
    {n : ℕ} (P : ExternalDirichletProblem n) :
    HelmholtzEquation P.k P.incident (exterior P.configuration) := by
  intro x hx
  exact helmholtzEquation_planeWave P.k P.direction P.direction_unit x
    (Set.mem_univ x)

structure ScatteringSolution {n : ℕ} (P : ExternalDirichletProblem n) where
  scattered : Point n → ℂ
  total : Point n → ℂ
  decomposition : ∀ x, total x = planeWave P.k P.direction x + scattered x
  total_smooth : ContDiffOn ℝ 2 total (exterior P.configuration)
  scattered_smooth : ContDiffOn ℝ 2 scattered (exterior P.configuration)
  total_helmholtz : HelmholtzEquation P.k total (exterior P.configuration)
  scattered_helmholtz : HelmholtzEquation P.k scattered (exterior P.configuration)
  sound_soft : SoundSoft P.configuration total
  outgoing : Sommerfeld n P.k scattered

def ExternalDirichletExistence {n : ℕ} (P : ExternalDirichletProblem n) : Prop :=
  Nonempty (ScatteringSolution P)

/-- Values assigned inside the obstacles are not physical observables. -/
def RellichUnique {n : ℕ} (P : ExternalDirichletProblem n) : Prop :=
  ∀ U V : ScatteringSolution P,
    Set.EqOn U.scattered V.scattered (exterior P.configuration)

structure RellichUniquenessCondition
    {n : ℕ} (P : ExternalDirichletProblem n) where
  zero_kernel :
    ∀ u : Point n → ℂ,
      ContDiffOn ℝ 2 u (exterior P.configuration) →
      HelmholtzEquation P.k u (exterior P.configuration) →
      Sommerfeld n P.k u →
      SoundSoft P.configuration u →
      Set.EqOn u (fun _ => 0) (exterior P.configuration)

structure RellichDifferenceData
    {n : ℕ} (P : ExternalDirichletProblem n)
    (U V : ScatteringSolution P) where
  helmholtz_difference :
    HelmholtzEquation P.k
      (fun x => U.total x - V.total x)
      (exterior P.configuration)
  outgoing_difference :
    Sommerfeld n P.k (fun x => U.total x - V.total x)

def RellichDifferenceClosure
    {n : ℕ} (P : ExternalDirichletProblem n) : Prop :=
  ∀ U V : ScatteringSolution P, RellichDifferenceData P U V

theorem sound_soft_boundary_is_zero
    {c : Configuration n} {u : Point n → ℂ}
    (h : SoundSoft c u) {b : Ball n} (hb : b ∈ c.balls)
    {x : Point n} (hx : x ∈ b.boundary) : u x = 0 :=
  (h b hb x hx).1

theorem scattering_difference_is_sound_soft
    {P : ExternalDirichletProblem n} (U V : ScatteringSolution P) :
    SoundSoft P.configuration (fun x => U.total x - V.total x) := by
  intro b hb x hx
  obtain ⟨hu,hcu⟩ := U.sound_soft b hb x hx
  obtain ⟨hv,hcv⟩ := V.sound_soft b hb x hx
  exact ⟨by simp [hu,hv], hcu.sub hcv⟩

theorem rellich_unique_scattering
    {P : ExternalDirichletProblem n} (R : RellichUniquenessCondition P)
    {U V : ScatteringSolution P} (D : RellichDifferenceData P U V) :
    Set.EqOn U.total V.total (exterior P.configuration) ∧
    Set.EqOn U.scattered V.scattered (exterior P.configuration) := by
  have hzero := R.zero_kernel (fun x => U.total x - V.total x)
    (U.total_smooth.sub V.total_smooth)
    D.helmholtz_difference D.outgoing_difference (scattering_difference_is_sound_soft U V)
  have ht : Set.EqOn U.total V.total (exterior P.configuration) :=
    fun _ hx => sub_eq_zero.mp (hzero hx)
  refine ⟨ht, ?_⟩
  intro x hx
  have eq := ht hx
  rw [U.decomposition, V.decomposition] at eq
  exact add_left_cancel eq

theorem rellichUnique_of_zero_kernel_and_difference_closure
    {n : ℕ} {P : ExternalDirichletProblem n}
    (R : RellichUniquenessCondition P)
    (hClosure : RellichDifferenceClosure P) :
    RellichUnique P := by
  intro U V
  exact (rellich_unique_scattering R (hClosure U V)).2

theorem scattering_solution_total_eq_of_rellichUnique
    {P : ExternalDirichletProblem n}
    (h : RellichUnique P) (U V : ScatteringSolution P) :
    Set.EqOn U.total V.total (exterior P.configuration) := by
  intro x hx
  rw [U.decomposition, V.decomposition, h U V hx]

theorem exists_unique_scattering_solution_of_wellposed
    {P : ExternalDirichletProblem n}
    (hExist : ExternalDirichletExistence P) (hUnique : RellichUnique P) :
    ∃ U : ScatteringSolution P, ∀ V : ScatteringSolution P,
      Set.EqOn U.total V.total (exterior P.configuration) ∧
      Set.EqOn U.scattered V.scattered (exterior P.configuration) := by
  obtain ⟨U⟩ := hExist
  exact ⟨U, fun V => ⟨scattering_solution_total_eq_of_rellichUnique hUnique U V,
    hUnique U V⟩⟩

theorem exterior_open (c : Configuration n) : IsOpen (exterior c) := by
  have fin := List.finite_toSet c.balls
  have hc : IsClosed c.carrier := by
    apply fin.isClosed_biUnion (f := Ball.carrier)
    intro b _
    apply isClosed_le _ continuous_const
    unfold euclidean dot
    fun_prop
  exact hc.isOpen_compl

theorem exterior_far (c : Configuration n) :
    ∃ B : ℝ, ∀ x : Point n, B ≤ euclidean x → x ∈ exterior c := by
  let cost (b : Ball n) := 2 * b.radius ^ 2 + 2 * dot b.center b.center
  obtain ⟨M,hM⟩ := ((List.finite_toSet c.balls).image cost).bddAbove
  refine ⟨|M| + 1, ?_⟩
  intro x hx hm
  obtain ⟨b,hb,hxb⟩ := Set.mem_iUnion₂.mp hm
  have hi : dot x x ≤ 2 * dot (x - b.center) (x - b.center) +
      2 * dot b.center b.center := by
    simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (x i - 2 * b.center i)]
  change euclidean (x - b.center) ≤ b.radius at hxb
  have hr : 0 ≤ euclidean (x - b.center) := Real.sqrt_nonneg _
  have hh : cost b ≤ M := hM ⟨b,hb,rfl⟩
  unfold cost at hh
  have hb2 := pow_le_pow_left₀ hr hxb 2
  rw [euclidean_sq] at hb2
  have hx2 := pow_le_pow_left₀ (by positivity : 0 ≤ |M| + 1) hx 2
  rw [euclidean_sq] at hx2
  nlinarith [le_abs_self M, abs_nonneg M, sq_nonneg |M|]

theorem helmholtz_sub {s : Set (Point n)} (hs : IsOpen s)
    {u v : Point n → ℂ} {k : ℝ} (hu : ContDiffOn ℝ 2 u s)
    (hv : ContDiffOn ℝ 2 v s) (fu : HelmholtzEquation k u s)
    (fv : HelmholtzEquation k v s) :
    HelmholtzEquation k (fun x => u x - v x) s := by
  intro x hx
  have hdiff (i : Fin n) : secondDirectionalDerivative i (fun y => u y - v y) x =
      secondDirectionalDerivative i u x - secondDirectionalDerivative i v x := by
    have hnear : Set.EqOn (directionalDerivative i (fun y => u y - v y))
        (fun y => directionalDerivative i u y - directionalDerivative i v y) s := by
      intro y hy
      unfold directionalDerivative
      rw [fderiv_fun_sub ((hu.contDiffAt (hs.mem_nhds hy)).differentiableAt (by norm_num))
        ((hv.contDiffAt (hs.mem_nhds hy)).differentiableAt (by norm_num))]
      rfl
    have first {g : Point n → ℂ} (hg : ContDiffOn ℝ 2 g s) :
        DifferentiableAt ℝ (directionalDerivative i g) x := by
      have h : ContDiffAt ℝ 1 (fderiv ℝ g) x :=
        (hg.contDiffAt (hs.mem_nhds hx)).fderiv_right (by norm_num)
      exact (h.clm_apply (contDiffAt_const (c := (Pi.single i 1 : Point n)))).differentiableAt
        (by norm_num)
    have hlocal := (hnear.eventuallyEq_nhdsWithin (a := x))
    rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx)] at hlocal
    unfold secondDirectionalDerivative
    change fderiv ℝ (directionalDerivative i _) x _ = _ - _
    rw [hlocal.fderiv_eq, fderiv_fun_sub (first hu) (first hv)]
    rfl
  have hu0 := fu x hx
  have hv0 := fv x hx
  simp only [HelmholtzOperator, laplacian, hdiff, Finset.sum_sub_distrib] at hu0 hv0 ⊢
  linear_combination (norm := ring) hu0 - hv0

theorem scattering_difference_closure (P : ExternalDirichletProblem n) :
    RellichDifferenceClosure P := by
  intro U V
  have ho := exterior_open P.configuration
  refine ⟨helmholtz_sub ho U.total_smooth V.total_smooth
    U.total_helmholtz V.total_helmholtz, ?_⟩
  have hd : (fun x => U.total x - V.total x) =
      (fun x => U.scattered x - V.scattered x) := by
    funext x
    rw [U.decomposition, V.decomposition]
    ring
  rw [hd]
  intro ε he
  obtain ⟨r,hr,hu⟩ := U.outgoing (ε/2) (half_pos he)
  obtain ⟨t,_,hv⟩ := V.outgoing (ε/2) (half_pos he)
  obtain ⟨B,hB⟩ := exterior_far P.configuration
  refine ⟨max (max r t) B, hr.trans_le ((le_max_left r t).trans (le_max_left _ _)), ?_⟩
  intro x hx
  obtain ⟨hrt,hb⟩ := max_le_iff.mp hx
  obtain ⟨hx1,hx2⟩ := max_le_iff.mp hrt
  have nh := ho.mem_nhds (hB x hb)
  rw [fderiv_fun_sub ((U.scattered_smooth.contDiffAt nh).differentiableAt (by norm_num))
    ((V.scattered_smooth.contDiffAt nh).differentiableAt (by norm_num)),
    sub_apply, mul_sub (Complex.I * (P.k : ℂ)) (U.scattered x) (V.scattered x),
    sub_sub_sub_comm, mul_sub]
  exact (norm_sub_le _ _).trans_lt (by simpa using add_lt_add (hu x hx1) (hv x hx2))

theorem rellichUnique_of_zero_kernel {P : ExternalDirichletProblem n}
    (R : RellichUniquenessCondition P) : RellichUnique P :=
  rellichUnique_of_zero_kernel_and_difference_closure R (scattering_difference_closure P)

theorem exists_unique_scattering_solution_of_rellich_certificate
    {P : ExternalDirichletProblem n} (hExist : ExternalDirichletExistence P)
    (R : RellichUniquenessCondition P) :
    ∃ U : ScatteringSolution P, ∀ V : ScatteringSolution P,
      Set.EqOn U.total V.total (exterior P.configuration) ∧
      Set.EqOn U.scattered V.scattered (exterior P.configuration) :=
  exists_unique_scattering_solution_of_wellposed hExist
    (rellichUnique_of_zero_kernel R)

/-- A plane wave cannot have a zero exterior trace at an accessible boundary
point. This rules out the old patch-by-zero construction. -/
theorem scattered_not_identically_zero
    {P : ExternalDirichletProblem n} (U : ScatteringSolution P)
    {b : Ball n} (hb : b ∈ P.configuration.balls)
    {x : Point n} (hx : x ∈ b.boundary)
    (ha : x ∈ closure (exterior P.configuration)) :
    ¬ Set.EqOn U.scattered (fun _ => 0) (exterior P.configuration) := by
  intro hz
  obtain ⟨hu,hc⟩ := U.sound_soft b hb x hx
  haveI := mem_closure_iff_nhdsWithin_neBot.mp ha
  have hp : ContinuousWithinAt (planeWave P.k P.direction) (exterior P.configuration) x :=
    (planeWave_contDiff P.k P.direction).continuous.continuousWithinAt
  have he : Set.EqOn U.total (planeWave P.k P.direction) (exterior P.configuration) := by
    intro y hy
    rw [U.decomposition, hz hy, add_zero]
  have h := tendsto_nhds_unique (hc.tendsto.congr' (he.eventuallyEq_nhdsWithin)) hp.tendsto
  exact Complex.exp_ne_zero _ (h.symm.trans hu)

/-- At a rightmost point of a finite nonempty array, points immediately
farther along the selected axis lie in the exterior. -/
theorem accessible_boundary (c : Configuration n) (i : Fin n)
    (hc : c.balls ≠ []) :
    ∃ b ∈ c.balls, ∃ x ∈ b.boundary, x ∈ closure (exterior c) := by
  classical
  have hne : c.balls.toFinset.Nonempty := by
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil c.balls hc
    exact ⟨b, List.mem_toFinset.mpr hb⟩
  obtain ⟨b,hb,hmax⟩ := c.balls.toFinset.exists_max_image
    (fun a => a.center i + a.radius) hne
  let x : Point n := b.center + Pi.single i b.radius
  refine ⟨b, List.mem_toFinset.mp hb, x, ?_, ?_⟩
  · change euclidean (b.center + Pi.single i b.radius - b.center) = b.radius
    rw [add_sub_cancel_left]
    have hd : dot (Pi.single i b.radius) (Pi.single i b.radius) = b.radius ^ 2 := by
      unfold dot
      rw [Finset.sum_eq_single i]
      · simp [pow_two]
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    rw [euclidean, hd, Real.sqrt_sq b.radius_pos.le]
  · rw [Metric.mem_closure_iff]
    intro ε he
    let y : Point n := x + Pi.single i (ε / 2)
    refine ⟨y, ?_, ?_⟩
    · intro hy
      obtain ⟨a, ha, hya⟩ := Set.mem_iUnion₂.mp hy
      change euclidean (y - a.center) ≤ a.radius at hya
      have hmax' : a.center i + a.radius ≤ b.center i + b.radius :=
        hmax a (List.mem_toFinset.mpr ha)
      have bound : (y - a.center) i ≤ euclidean (y - a.center) := by
        let v := y - a.center
        have h2 : v i * v i ≤ dot v v :=
          Finset.single_le_sum (f := fun j => v j * v j)
            (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
        have h0 : 0 ≤ euclidean v := Real.sqrt_nonneg _
        change v i ≤ euclidean v
        nlinarith [euclidean_sq v]
      simp only [Pi.sub_apply, y, x, Pi.add_apply, Pi.single_eq_same] at bound
      linarith
    · rw [dist_comm, dist_eq_norm]
      change ‖x + Pi.single i (ε / 2) - x‖ < ε
      rw [add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos he)]
      exact half_lt_self he

theorem nonempty_obstacle_scatters {P : ExternalDirichletProblem n}
    (U : ScatteringSolution P) (hc : P.configuration.balls ≠ []) :
    ¬ Set.EqOn U.scattered (fun _ => 0) (exterior P.configuration) := by
  have hn : 0 < n := by
    by_contra h
    have hz : n = 0 := Nat.eq_zero_of_not_pos h
    subst n
    have hu := P.direction_unit
    simp [dot] at hu
  obtain ⟨b,hb,x,hx,hcl⟩ := accessible_boundary P.configuration ⟨0,hn⟩ hc
  exact scattered_not_identically_zero U hb hx hcl

def JetIndex (n m : ℕ) :=
  {l : List (Fin n) // l.length ≤ m}

/-- Jet entries cannot be supplied independently of the function. -/
structure JetField (n m : ℕ) where
  value : Point n → ℂ

def JetField.jet (J : JetField n m) (a : JetIndex n m) : Point n → ℂ :=
  iteratedDirectionalDerivative a.val J.value

def CmError (K : Set (Point n)) (u v : JetField n m) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ a x, x ∈ K → ‖u.jet a x - v.jet a x‖ < ε

theorem cm_error_triangle {n m : ℕ} {K : Set (Point n)}
    {u v w : JetField n m} {ε₁ ε₂ : ℝ}
    (h₁ : CmError K u v ε₁) (h₂ : CmError K v w ε₂) :
    CmError K u w (ε₁ + ε₂) := by
  refine ⟨add_pos h₁.1 h₂.1, ?_⟩
  intro a x hx
  calc
    ‖u.jet a x - w.jet a x‖ =
        ‖(u.jet a x - v.jet a x) + (v.jet a x - w.jet a x)‖ := by
          congr 1
          ring
    _ ≤ ‖u.jet a x - v.jet a x‖ + ‖v.jet a x - w.jet a x‖ :=
      norm_add_le _ _
    _ < ε₁ + ε₂ := add_lt_add (h₁.2 a x hx) (h₂.2 a x hx)

theorem cm_error_controls_values {K : Set (Point n)}
    {u v : JetField n m} {ε : ℝ} (h : CmError K u v ε) :
    ∀ x ∈ K, ‖u.value x - v.value x‖ < ε :=
  h.2 ⟨[], Nat.zero_le m⟩

def FiniteJetSample (n m : ℕ) :=
  List (JetIndex n m × Point n)

def FiniteJetError (S : FiniteJetSample n m) (u v : JetField n m)
    (ε : ℝ) : Prop :=
  0 < ε ∧
    ∀ (q : JetIndex n m × Point n), List.Mem q S →
      ‖u.jet q.1 q.2 - v.jet q.1 q.2‖ < ε

theorem cm_error_restricts_to_finite_jet
    {n m : ℕ} {K : Set (Point n)}
    {S : FiniteJetSample n m} {u v : JetField n m} {ε : ℝ}
    (h : CmError K u v ε)
    (hS : ∀ (q : JetIndex n m × Point n), List.Mem q S → q.2 ∈ K) :
    FiniteJetError S u v ε := by
  refine ⟨h.1, ?_⟩
  intro q hq
  exact h.2 q.1 q.2 (hS q hq)

structure HelmholtzTarget (n m : ℕ) (k : ℝ) where
  carrier : Set (Point n)
  neighborhood : Set (Point n)
  field : Point n → ℂ
  carrier_nonempty : carrier.Nonempty
  carrier_compact : IsCompact carrier
  carrier_subset_neighborhood : carrier ⊆ neighborhood
  neighborhood_open : IsOpen neighborhood
  field_smooth : ContDiffOn ℝ 2 field neighborhood
  jet_smooth : ContDiffOn ℝ m field neighborhood
  complement_connected : IsConnected carrierᶜ
  helmholtz : HelmholtzEquation k field neighborhood

abbrev HelmholtzTarget2D := HelmholtzTarget 2

def HelmholtzTarget.jets {k : ℝ} (T : HelmholtzTarget n m k) : JetField n m :=
  ⟨T.field⟩

theorem helmholtz_target_jets_are_derivatives {k : ℝ}
    (T : HelmholtzTarget n m k) (a : JetIndex n m) :
    T.jets.jet a = iteratedDirectionalDerivative a.val T.field := rfl

theorem helmholtz_target_value_is_helmholtz {k : ℝ}
    (T : HelmholtzTarget2D m k) : HelmholtzEquation2D k T.field T.neighborhood :=
  (helmholtzEquation2D_iff _ _ _).mpr T.helmholtz

/-- All physical approximations carry one exterior PDE solution. The jet
is calculated, not a field in which a caller can supply a table. -/
structure ExteriorSynthesisWitness {n m : ℕ}
    (P : ExternalDirichletProblem n) (K : Set (Point n))
    (v : JetField n m) (ε b₀ : ℝ) where
  solution : ScatteringSolution P
  clearance : P.configuration.clearance K b₀
  regularity : ContDiffOn ℝ m solution.total (exterior P.configuration)
  approximation : CmError K ⟨solution.total⟩ v ε

structure SynthesisWitness (n m : ℕ) (k : ℝ) (d : Point n)
    (K : Set (Point n)) (v : JetField n m) (ε b₀ : ℝ) where
  problem : ExternalDirichletProblem n
  fixed_incident : problem.k = k ∧ problem.direction = d
  witness : ExteriorSynthesisWitness problem K v ε b₀

theorem clearance_in_exterior {K : Set (Point n)} {b₀ : ℝ} {c : Configuration n}
    (h : c.clearance K b₀) : K ⊆ exterior c := by
  intro x hx hmem
  obtain ⟨b,hb,he⟩ := Set.mem_iUnion₂.mp hmem
  change euclidean (x - b.center) ≤ b.radius at he
  exact (not_lt_of_ge (sub_nonpos.mpr he)) (h.1.trans (h.2 b hb x hx))

theorem synthesis_value_error {k ε b₀ : ℝ} {d : Point n}
    {K : Set (Point n)} {v : JetField n m}
    (w : SynthesisWitness n m k d K v ε b₀) :
    ∀ x ∈ K, ‖w.witness.solution.total x - v.value x‖ < ε :=
  cm_error_controls_values w.witness.approximation

def LocalSynthesis (n m : ℕ) : Prop :=
  2 ≤ n ∧ ∀ (k : ℝ), 0 < k → ∀ (d : Point n), dot d d = 1 →
    ∀ (T : HelmholtzTarget n m k) (ε b₀ : ℝ), 0 < ε → 0 < b₀ →
      Nonempty (SynthesisWitness n m k d T.carrier T.jets ε b₀)

/-- A finite quadrature step. Frequencies are tied to the same k; the
incoming plane wave has unit coefficient. Analytic density and realization
of these intermediate fields are separate hypotheses. -/
structure WavePacket (n : ℕ) where
  count : ℕ
  amplitude : Fin count → ℂ
  direction : Fin count → Point n
  unit : ∀ j, dot (direction j) (direction j) = 1

def WavePacket.output (A : WavePacket n) (k : ℝ) (d : Point n) (m : ℕ) : JetField n m :=
  ⟨fun x => planeWave k d x +
    ∑ j, A.amplitude j * planeWave k (A.direction j) x⟩

structure HerglotzApproximation (n m : ℕ) where
  approximation :
    ∀ (k : ℝ), 0 < k → ∀ (d : Point n), dot d d = 1 →
      ∀ (T : HelmholtzTarget n m k) (η : ℝ), 0 < η →
        ∃ A : WavePacket n, CmError T.carrier (A.output k d m) T.jets η

structure PassiveRealization (n m : ℕ) where
  realize :
    ∀ (k : ℝ), 0 < k → ∀ (d : Point n), dot d d = 1 →
      ∀ (T : HelmholtzTarget n m k) (A : WavePacket n)
        (η b₀ : ℝ), 0 < η → 0 < b₀ →
        Nonempty (SynthesisWitness n m k d T.carrier (A.output k d m) η b₀)

theorem synthesis_from_analytic_interfaces (hn : 2 ≤ n)
    (R : HerglotzApproximation n m) (P : PassiveRealization n m) :
    LocalSynthesis n m := by
  refine ⟨hn, ?_⟩
  intro k hk d hd T ε b₀ hε hb₀
  have half := half_pos hε
  obtain ⟨A, ha⟩ := R.approximation k hk d hd T (ε / 2) half
  obtain ⟨w⟩ := P.realize k hk d hd T A (ε / 2) b₀ half hb₀
  refine ⟨⟨w.problem, w.fixed_incident, ⟨w.witness.solution,
    w.witness.clearance, w.witness.regularity, ?_⟩⟩⟩
  simpa [add_halves] using cm_error_triangle w.witness.approximation ha

abbrev HelmholtzRunge2D := HerglotzApproximation 2
abbrev PassiveExteriorRealizer2D := PassiveRealization 2

theorem helmholtz_runge_gives_finite_jet
    (R : HelmholtzRunge2D m) {k : ℝ} (hk : 0 < k)
    (d : Point2) (hd : UnitDirection2D d) {T : HelmholtzTarget2D m k}
    {S : FiniteJetSample 2 m} {η : ℝ} (hη : 0 < η)
    (hS : ∀ (q : JetIndex 2 m × Point2), List.Mem q S → q.2 ∈ T.carrier) :
    ∃ A : WavePacket 2, FiniteJetError S (A.output k d m) T.jets η := by
  obtain ⟨a, ha⟩ := R.approximation k hk d hd T η hη
  exact ⟨a, cm_error_restricts_to_finite_jet ha hS⟩

theorem runge_and_passive_2d
    (R : HelmholtzRunge2D m) (P : PassiveExteriorRealizer2D m) :
    LocalSynthesis 2 m :=
  synthesis_from_analytic_interfaces (le_refl 2) R P

theorem helmholtz_runge_and_exterior_realizer
    (R : HelmholtzRunge2D m) (P : PassiveExteriorRealizer2D m)
    {k : ℝ} (hk : 0 < k) (d : Point2) (hd : UnitDirection2D d)
    (T : HelmholtzTarget2D m k) (ε b₀ : ℝ) (hε : 0 < ε) (hb₀ : 0 < b₀) :
    ∃ Q : ExternalDirichletProblem 2,
      Q.k = k ∧ Q.direction = d ∧
        Nonempty (ExteriorSynthesisWitness Q T.carrier T.jets ε b₀) := by
  obtain ⟨w⟩ := (runge_and_passive_2d R P).2 k hk d hd T ε b₀ hε hb₀
  exact ⟨w.problem, w.fixed_incident.1, w.fixed_incident.2, ⟨w.witness⟩⟩

abbrev DiscreteHerglotzTerm2D :=
  ℂ × {d : Point2 // UnitDirection2D d}

def discreteHerglotz2D (N : ℕ) (terms : Fin N → DiscreteHerglotzTerm2D)
    (x : Point2) : ℂ :=
  ∑ j, (terms j).1 * planeWave 1 (terms j).2.val x

theorem discreteHerglotz2D_add
    {N : ℕ} (a b : Fin N → DiscreteHerglotzTerm2D) (x : Point2)
    (hdir : ∀ j, (a j).2 = (b j).2) :
    discreteHerglotz2D N
        (fun j => ((a j).1 + (b j).1, (a j).2)) x =
      discreteHerglotz2D N a x + discreteHerglotz2D N b x := by
  simp only [discreteHerglotz2D]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hdir j]
  ring

/-!
## An unconditional boundary for any proposed main theorem

The physical theorem cannot quantify over arbitrary targets without an
admissibility hypothesis.  The following metric lemma is an unconditional
formal obstruction.  A continuous (1-Lipschitz) invariant that vanishes on
all realizable values prevents approximation of a target on which it is
nonzero.  The shell-flux argument in the manuscript is an analytic instance
of this pattern, while `one_not_uniformly_approximable_by_zero` is a fully
closed concrete counterexample to an unrestricted approximation statement.
-/

def UniformlyApproximable {X : Type} [PseudoMetricSpace X]
    (realizable : Set X) (target : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u ∈ realizable, dist u target < ε

structure LipschitzInvariantObstruction {X : Type} [PseudoMetricSpace X]
    (realizable : Set X) (target : X) where
  invariant : X → ℝ
  lipschitz : ∀ x y, |invariant x - invariant y| ≤ dist x y
  realized_zero : ∀ x, x ∈ realizable → invariant x = 0
  target_nonzero : invariant target ≠ 0

theorem not_uniformly_approximable_of_lipschitz_invariant
    {X : Type} [PseudoMetricSpace X]
    {realizable : Set X} {target : X}
    (h : LipschitzInvariantObstruction realizable target) :
    ¬ UniformlyApproximable realizable target := by
  intro ha
  let δ : ℝ := |h.invariant target| / 2
  have hδ : 0 < δ := half_pos (abs_pos.mpr h.target_nonzero)
  obtain ⟨u, hu, hdist⟩ := ha δ hδ
  have hbound := h.lipschitz u target
  have htarget : |h.invariant target| ≤ dist u target := by
    calc
      |h.invariant target| = |h.invariant u - h.invariant target| := by
        rw [h.realized_zero u hu]
        simp
      _ ≤ dist u target := hbound
  have hlt : dist u target < |h.invariant target| := by
    calc
      dist u target < δ := hdist
      _ < |h.invariant target| := by
        dsimp [δ]
        linarith [abs_pos.mpr h.target_nonzero]
  exact (not_lt_of_ge htarget) hlt

def zeroRealizationObstruction :
    LipschitzInvariantObstruction ({0} : Set ℝ) 1 where
  invariant := id
  lipschitz := by
    intro x y
    simp [id, Real.dist_eq]
  realized_zero := by
    intro x hx
    simpa using hx
  target_nonzero := by norm_num

theorem one_not_uniformly_approximable_by_zero :
    ¬ UniformlyApproximable ({0} : Set ℝ) 1 :=
  not_uniformly_approximable_of_lipschitz_invariant zeroRealizationObstruction

def constantField2D (c : ℂ) : Point2 → ℂ :=
  fun _ => c

theorem constantField2D_laplacian_zero
    {c : ℂ} :
    laplacian2D (constantField2D c) = fun _ => 0 := by
  have h0 : directionalDerivative 0 (constantField2D c) = fun _ => 0 := by
    funext x
    have hderiv : fderiv ℝ (fun _ : Point2 => c) x = 0 :=
      fderiv_const_apply (𝕜 := ℝ) c
    change (fderiv ℝ (fun _ : Point2 => c) x) (Pi.single 0 1) = 0
    rw [hderiv]
    simp
  have h1 : directionalDerivative 1 (constantField2D c) = fun _ => 0 := by
    funext x
    have hderiv : fderiv ℝ (fun _ : Point2 => c) x = 0 :=
      fderiv_const_apply (𝕜 := ℝ) c
    change (fderiv ℝ (fun _ : Point2 => c) x) (Pi.single 1 1) = 0
    rw [hderiv]
    simp
  have hzero (i : Fin 2) :
      directionalDerivative i (fun _ : Point2 => (0 : ℂ)) = fun _ => 0 := by
    funext x
    have hderiv : fderiv ℝ (fun _ : Point2 => (0 : ℂ)) x = 0 :=
      fderiv_const_apply (𝕜 := ℝ) (0 : ℂ)
    change (fderiv ℝ (fun _ : Point2 => (0 : ℂ)) x) (Pi.single i 1) = 0
    rw [hderiv]
    simp
  have hsecond0 :
      secondDirectionalDerivative 0 (constantField2D c) = fun _ => 0 := by
    unfold secondDirectionalDerivative
    rw [h0, hzero]
  have hsecond1 :
      secondDirectionalDerivative 1 (constantField2D c) = fun _ => 0 := by
    unfold secondDirectionalDerivative
    rw [h1, hzero]
  funext x
  simp only [laplacian2D, congrFun hsecond0 x, congrFun hsecond1 x,
    zero_add]

theorem nonzero_constant_not_helmholtz2D
    {k : ℝ} (hk : 0 < k) {c : ℂ} (hc : c ≠ 0)
    {Ω : Set Point2} (hΩ : Ω.Nonempty) :
    ¬ HelmholtzEquation2D k (constantField2D c) Ω := by
  intro h
  obtain ⟨x, hx⟩ := hΩ
  have heq := h x hx
  rw [constantField2D_laplacian_zero] at heq
  simp only [zero_add] at heq
  have hk0 : (k : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hk)
  have hksq : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hk0
  exact hc (by
    apply (mul_eq_zero.mp heq).resolve_left hksq)

end Passive
