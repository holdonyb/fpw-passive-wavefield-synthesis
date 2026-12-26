import Passive.PhysRig
import Passive.Interior

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}

namespace Layer
namespace Finish
variable {m : ℕ} {x d : Point n} {A : Rig n} (L : Driver A k)

def response (d : Point n) : Beam A k := L.lift (A.input k d)

/-- Exterior total field with a zero extension on the closed obstacles. -/
def total (d : Point n) : Point n → ℂ :=
  A.zone.indicator (fun y => planeWave k d y + (response L d).f y)

/-- The decomposition holds even at nonphysical interior points. -/
def scattered (d : Point n) (x : Point n) : ℂ := total L d x - planeWave k d x

lemma exterior_eq (d : Point n) (hx : x ∈ A.zone) :
    total L d x = planeWave k d x + (response L d).f x :=
  indicator_of_mem hx _

lemma scattered_near (d : Point n) (hx : x ∈ A.zone) :
    scattered L d =ᶠ[𝓝 x] (response L d).f := by
  filter_upwards [A.zoneOpen.mem_nhds hx] with y hy
  rw [scattered, exterior_eq L d hy, add_sub_cancel_left]

lemma scattered_regular (d : Point n) (hx : x ∈ A.zone) :
    Regular k (scattered L d) x :=
  ((response L d).smooth x hx).congr (scattered_near L d hx)

lemma plane_regular (k : ℝ) (hd : dot d d = 1) (x : Point n) :
    Regular k (planeWave k d) x := by
  have h : ContDiff ℝ ∞ (planeWave k d) := contDiff_infty.mpr
    fun m => planeWave_contDiff_order m k d
  exact ⟨h.contDiffAt, helmholtzEquation_planeWave k d hd x (mem_univ _)⟩

lemma total_regular (hd : dot d d = 1) (hx : x ∈ A.zone) :
    Regular k (total L d) x := by
  refine ((plane_regular k hd x).add ((response L d).smooth x hx)).congr ?_
  filter_upwards [A.zoneOpen.mem_nhds hx] with y hy
  exact exterior_eq L d hy

lemma smooth_of_regular {f : Point n → ℂ} (h : ∀ x ∈ A.zone, Regular k f x) (m : ℕ) :
    ContDiffOn ℝ m f A.zone :=
  fun x hx => ((h x hx).smooth.of_le (WithTop.coe_le_coe.mpr
    (show (m : ℕ∞) ≤ ⊤ from le_top))).contDiffWithinAt

lemma scattered_out (d : Point n) : Sommerfeld n k (scattered L d) := by
  apply Radiates.sommerfeld
  constructor
  · filter_upwards [A.eventuallyZone] with x hx
    exact scattered_regular L d hx
  · refine (response L d).out.limit.congr' ?_
    filter_upwards [A.eventuallyZone] with x hx
    have h := scattered_near L d hx
    rw [rad, rad, D, D, h.eq_of_nhds, h.fderiv_eq]

lemma boundary_rim {b : Ball n} (hx : x ∈ b.boundary) :
    ∃ u : Sph n, rim b u.val = x := by
  change euclidean (x - b.center) = b.radius at hx
  have hp := hx.symm ▸ b.radius_pos
  refine ⟨⟨ray (x - b.center), rayDot hp⟩, ?_⟩
  change b.center + b.radius • ray (x - b.center) = x
  rw [← hx, rayMul hp, add_sub_cancel]

lemma dirichlet (hL : L.Exact) (d : Point n) : SoundSoft A.config (total L d) := by
  intro b hb x hx
  obtain ⟨i, rfl⟩ := A.memConfig.mp hb
  have hnot : x ∉ A.zone := by
    intro hz
    exact (hz i).ne hx.symm
  have hz : total L d x = 0 := indicator_of_notMem hnot _
  refine ⟨hz, ?_⟩
  rw [A.exteriorConfig]
  change Tendsto (total L d) (𝓝[A.zone] x) (𝓝 (total L d x))
  rw [hz]
  have htrace : Tendsto (response L d).f (𝓝[A.zone] x) (𝓝 (-planeWave k d x)) := by
    obtain ⟨u,rfl⟩ := boundary_rim hx
    have h := (response L d).trace i u
    unfold response at h
    rw [hL] at h
    exact h
  have hplane := ((planeWave_contDiff k d).continuous.continuousAt
    (x := x)).continuousWithinAt (s := A.zone)
  have hsum := hplane.tendsto.add htrace
  rw [add_neg_cancel] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (exterior_eq L d hy).symm

def problem (A : Rig n) (hk : 0 < k) (hd : dot d d = 1) :
    ExternalDirichletProblem n :=
  ⟨k, d, A.config, hk, hd⟩

lemma total_smooth (hd : dot d d = 1) (m : ℕ) :
    ContDiffOn ℝ m (total L d) A.zone :=
  smooth_of_regular (fun _ hx => total_regular L hd hx) m

lemma total_pde (hd : dot d d = 1) :
    HelmholtzEquation k (total L d) A.zone :=
  fun _ hx => (total_regular L hd hx).pde

def solution (hk : 0 < k) (hd : dot d d = 1) (hL : L.Exact) :
    ScatteringSolution (problem A hk hd) where
  total := total L d
  scattered := scattered L d
  decomposition := by
    intro x
    exact (add_sub_cancel _ _).symm
  total_smooth := by
    change ContDiffOn ℝ 2 (total L d) (exterior A.config)
    rw [A.exteriorConfig]
    exact total_smooth L hd 2
  scattered_smooth := by
    change ContDiffOn ℝ 2 (scattered L d) (exterior A.config)
    rw [A.exteriorConfig]
    exact smooth_of_regular (fun _ hx => scattered_regular L d hx) 2
  total_helmholtz := by
    change HelmholtzEquation k (total L d) (exterior A.config)
    rw [A.exteriorConfig]
    exact total_pde L hd
  scattered_helmholtz := by
    change HelmholtzEquation k (scattered L d) (exterior A.config)
    rw [A.exteriorConfig]
    exact fun _ hx => (scattered_regular L d hx).pde
  sound_soft := dirichlet L hL d
  outgoing := scattered_out L d

lemma clearance {K : Set (Point n)} {R b : ℝ} (hb : 0 < b)
    (hK : ∀ x ∈ K, euclidean x + b ≤ R) (hA : A.Remote R) :
    A.config.clearance K b := by
  refine ⟨hb, ?_⟩
  intro a ha x hx
  obtain ⟨i, rfl⟩ := A.memConfig.mp ha
  rw [ecomm]
  linarith [hK x hx, hA i, elower (A.b i).center x]

lemma field_error (m : ℕ) (d : Point n) (P : WavePacket n) {R δ : ℝ}
    (hδ : 0 < δ) (hA : A.Remote R) (hL : L.Realizes d (Runge.packet P k) R (δ/2))
    (hx : euclidean x ≤ R) :
    ‖total L d x - (P.output k d m).value x‖ < δ := by
  rw [exterior_eq L d (A.controls hA hx)]
  change ‖planeWave k d x + (response L d).f x -
    (planeWave k d x + Runge.packet P k x)‖ < δ
  rw [add_sub_add_left_eq_sub]
  exact (hL x hx).trans_lt (half_lt_self hδ)

lemma output_smooth (P : WavePacket n) (k : ℝ) (hd : dot d d = 1) (m q : ℕ) :
    ContDiff ℝ q (P.output k d m).value := by
  rw [Runge.output_eq P k ⟨d,hd⟩ m]
  exact Runge.packet_contDiff _ _ _

lemma output_pde (P : WavePacket n) (k : ℝ) (hd : dot d d = 1) (m : ℕ)
    (U : Set (Point n)) : HelmholtzEquation k (P.output k d m).value U := by
  rw [Runge.output_eq P k ⟨d,hd⟩ m]
  exact Runge.packet_pde _ _ _

end Finish

/-- A value approximation by exact boundary responses suffices for the full
physical realization, including every requested jet on the target compact. -/
theorem finish_realization {n : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (value : ∀ (k : ℝ), 0 < k → ∀ (d : Point n), dot d d = 1 →
      ∀ (P : WavePacket n) (B e : ℝ), 0 < B → 0 < e →
        ∃ (A : Rig n) (L : Driver A k), A.Remote B ∧ L.Exact ∧
          L.Realizes d (fun x => ∑ j, P.amplitude j * planeWave k (P.direction j) x) B e) :
    Nonempty (PassiveRealization n m) := by
  refine ⟨⟨?_⟩⟩
  intro k hk d hd T P η b hη hb
  obtain ⟨B,δ,hB,hδ,hest⟩ := interior hn hk m T.carrier_compact hη
  obtain ⟨C,_,hC⟩ := ebound T.carrier_compact
  let R := max B (C+b)
  have hBR : B ≤ R := le_max_left _ _
  have hK (x : Point n) (hx : x ∈ T.carrier) : euclidean x + b ≤ R :=
    (add_le_add_left (hC x hx) b).trans (le_max_right _ _)
  obtain ⟨A,L,hA,hL,herr⟩ := value k hk d hd P R (δ/2) (hB.trans_le hBR) (half_pos hδ)
  have hs : region n B ⊆ A.zone := fun _ hx =>
    A.controls hA (le_trans hx hBR)
  refine ⟨⟨Finish.problem A hk hd, ⟨rfl,rfl⟩,
    ⟨Finish.solution L hk hd hL, Finish.clearance hb hK hA, ?_, ?_⟩⟩⟩
  · change ContDiffOn ℝ m (Finish.total L d) (exterior A.config)
    rw [A.exteriorConfig]
    exact Finish.total_smooth L hd m
  · refine hest A.zone A.zoneOpen hs (Finish.total L d) (P.output k d m).value
      (Finish.total_smooth L hd 2) (Finish.total_smooth L hd m) (Finish.total_pde L hd)
      (Finish.output_smooth P k hd m 2).contDiffOn
      (Finish.output_smooth P k hd m m).contDiffOn (Finish.output_pde P k hd m _) ?_
    intro x hx
    exact Finish.field_error L m d P hδ hA herr (le_trans hx hBR)

end Layer
end Physical
end Passive
end
