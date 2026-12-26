import Passive.Packets
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smooth cutoff for the original target and unconditional value approximation. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
namespace Passive
namespace Runge
variable {n : ℕ} {K : Set (Point n)} [CompactSpace K] {k : ℝ}
open Complex (I)

variable {m : ℕ} {f g : Point n → ℂ}

theorem derivative_congr {x : Point n} (he : f =ᶠ[𝓝 x] g) (i : Fin n) :
    directionalDerivative i f =ᶠ[𝓝 x] directionalDerivative i g := by
  filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
  exact congrArg (fun A : Point n →L[ℝ] ℂ => A (Pi.single i 1)) hy

theorem iterated_congr {x : Point n} (he : f =ᶠ[𝓝 x] g) (l : List (Fin n)) :
    iteratedDirectionalDerivative l f =ᶠ[𝓝 x] iteratedDirectionalDerivative l g := by
  induction l with
  | nil => exact he
  | cons i l ih => exact derivative_congr ih i

theorem operator_congr {x : Point n} (k : ℝ) (he : f =ᶠ[𝓝 x] g) :
    HelmholtzOperator k f x = HelmholtzOperator k g x := by
  rw [HelmholtzOperator, HelmholtzOperator, he.eq_of_nhds]
  exact congrArg (· + (k : ℂ)^2 * g x) (Finset.sum_congr rfl fun i _ =>
    ((derivative_congr (derivative_congr he i) i).eq_of_nhds))

structure Cutoff (T : HelmholtzTarget n m k) where
  field : Point n → ℂ
  compact : HasCompactSupport field
  two : ContDiff ℝ 2 field
  smooth : ContDiff ℝ m field
  near : ∀ x ∈ T.carrier, field =ᶠ[𝓝 x] T.field

theorem Cutoff.disjoint {T : HelmholtzTarget n m k} (F : Cutoff T) :
    Disjoint T.carrier (tsupport (HelmholtzOperator k F.field)) := by
  rw [Set.disjoint_left]
  intro x hx
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [(F.near x hx).eventuallyEq_nhds,
    T.neighborhood_open.mem_nhds (T.carrier_subset_neighborhood hx)] with y hy hyt
  exact (operator_congr k hy).trans (T.helmholtz y hyt)

theorem exists_cutoff (T : HelmholtzTarget n m k) : Nonempty (Cutoff T) := by
  obtain ⟨R,hR⟩ := T.carrier_compact.isBounded.subset_ball 0
  let U := T.neighborhood ∩ ball (0 : Point n) R
  have ho : IsOpen U := T.neighborhood_open.inter isOpen_ball
  obtain ⟨a,ha,hd,_⟩ := ho.exists_contDiff_support_eq (n := ⊤)
  have hm (x : Point n) (hx : x ∈ T.carrier) : 0 < ‖a x‖ := by
    rw [norm_pos_iff, ← Function.mem_support, ha]
    exact ⟨T.carrier_subset_neighborhood hx,hR hx⟩
  obtain ⟨x,hx,hmin⟩ := T.carrier_compact.exists_isMinOn T.carrier_nonempty
    hd.continuous.norm.continuousOn
  have hp := hm x hx
  let b : ContDiffBump (0:ℝ) := ⟨‖a x‖/4, ‖a x‖/2, by linarith, by linarith⟩
  let χ (y : Point n) := 1 - b (a y)
  let F (y : Point n) := χ y • T.field y
  have hz (y : Point n) (hy : y ∉ U) : F =ᶠ[𝓝 y] fun _ => 0 := by
    have h₀ : a y = 0 := by simpa [← ha, Function.mem_support] using hy
    have ht : Tendsto a (𝓝 y) (𝓝 0) := h₀ ▸ hd.continuous.tendsto y
    filter_upwards [ht b.eventuallyEq_one] with z h
    change b (a z) = 1 at h
    simp [F, χ, h]
  have smooth (l : ℕ) (hg : ContDiffOn ℝ l T.field T.neighborhood) :
      ContDiff ℝ l F := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · have ha' : ContDiff ℝ (l : ℕ∞) a := hd.of_le (by exact_mod_cast le_top)
      have hc : ContDiff ℝ l χ := contDiff_const.sub (b.contDiff.comp ha')
      exact hc.contDiffAt.smul (hg.contDiffAt (T.neighborhood_open.mem_nhds hy.1))
    · exact contDiffAt_const.congr_of_eventuallyEq (hz y hy)
  refine ⟨F,?_,smooth 2 T.field_smooth,smooth m T.jet_smooth,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
    intro y hy
    by_contra hh
    exact hy ((hz y (fun h => hh (ball_subset_closedBall h.2))).eq_of_nhds)
  · intro y hy
    have hl : ‖a x‖ ≤ ‖a y‖ := hmin.le hy
    have ha' : ‖a x‖/2 < ‖a y‖ := by linarith
    filter_upwards [(isOpen_lt continuous_const hd.continuous.norm).mem_nhds ha'] with z h
    have hb : b (a z) = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt h)
    simp [F,χ,hb]


theorem value_approximation (hn : 2 ≤ n) (hk : 0 < k)
    (T : HelmholtzTarget n m k) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : WavePacket n, ∀ x ∈ T.carrier, ‖packet A k x - T.field x‖ < ε := by
  obtain ⟨F⟩ := exists_cutoff T
  letI := isCompact_iff_compactSpace.mp T.carrier_compact
  let j : Fin n := ⟨0,by omega⟩
  obtain ⟨A,hA⟩ := packet_values T.carrier hk F.two F.compact
    (connected_visible T.carrier_compact T.complement_connected.isPreconnected F.disjoint j) hε
  exact ⟨A,fun x hx => (F.near x hx).eq_of_nhds ▸ hA x hx⟩

/-- Zero-order Runge approximation for the original target and packet types. -/
def herglotz_values (hn : 2 ≤ n) : HerglotzApproximation n 0 where
  approximation := by
    intro k hk d hd T η hη
    obtain ⟨A,h⟩ := value_approximation hn hk T hη
    refine ⟨withIncident A ⟨d,hd⟩,hη,?_⟩
    rintro ⟨l,hl⟩ x hx
    have he : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst l
    change ‖((withIncident A ⟨d,hd⟩).output k d 0).value x - T.field x‖ < η
    rw [withIncident_eq A k ⟨d,hd⟩]
    exact h x hx

end Runge
end Passive
end
