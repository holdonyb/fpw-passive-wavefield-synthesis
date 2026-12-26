import Passive.ExteriorGeometry
import Passive.WeightedDensity
import Mathlib.Analysis.Complex.Tietze

/-! Local unique continuation at exactly C² regularity, and propagation
from the far field throughout the connected exterior. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
namespace Continuation
variable {n : ℕ}
variable {r : ℝ} {k : ℝ} {x : Point n} {u : Point n → ℂ}
variable {g : ℝ → ℝ}

open Physical.Layer.Interior

/-- For the fixed frequency, all plane waves share one radial multiplier. -/
lemma Admissible.packet (hg : Admissible r g) (hr : 0 < r)
    (A : WavePacket n) (k : ℝ) (d : Runge.Direction n) (x : Point n) :
    Runge.conv (weight g) (Runge.packet A k) x =
      Interior.multiplier (weight g) k d.val * Runge.packet A k x := by
  have h := Runge.averaged_packet A k hg.weight_cont (hg.weight_compact hr) [] x
  change Runge.packet (Runge.averaged A k (weight g)) k x =
    Runge.conv (weight g) (Runge.packet A k) x at h
  rw [← h,Runge.packet,Runge.packet,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he := Interior.multiplier_constant hg.weight_cont
    (fun x y hxy => by rw [weight,weight,hxy]) k (A.unit i) d.property
  change A.amplitude i * Interior.multiplier (weight g) k (A.direction i) *
    planeWave k (A.direction i) x = _
  rw [he]
  ring

variable {U : Set (Point n)} {v : Point n → ℂ}

/-- At a zero of a classical solution, all local radial averages vanish.
The continuous extension only enters the integration on a compact ball. -/
lemma zero_average (hn : 2 ≤ n) (hk : 0 < k) (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (he : HelmholtzEquation k u U)
    (hr : 0 < r) (hb : closedBall x r ⊆ U) (hv : Continuous v)
    (heq : Set.EqOn v u (closedBall x r)) (hz : u x = 0) (hg : Admissible r g) :
    Runge.conv (weight g) v x = 0 := by
  let M := Interior.multiplier (weight g) k (axis hn).val
  by_contra hne
  obtain ⟨ε,hε,hsmall⟩ := exists_pos_mul_lt (norm_pos_iff.mpr hne)
    ((∫ y : Point n, ‖weight g y‖) + ‖M‖)
  obtain ⟨A,hA⟩ := local_packet hn hk 2 hr hU hb u hu hu he hε
  have ha (y : Point n) (hy : y ∈ closedBall x r) :
      ‖Runge.packet A k y - u y‖ < ε := cm_error_controls_values hA y hy
  have hzero := ha x (mem_closedBall_self hr.le)
  rw [hz,sub_zero] at hzero
  have hd : ‖Runge.conv (weight g) v x - M * Runge.packet A k x‖ ≤
      (∫ y : Point n, ‖weight g y‖) * ε := by
    rw [show M * Runge.packet A k x = _ from (hg.packet hr A k (axis hn) x).symm]
    apply Runge.conv_error hg.weight_cont (hg.weight_compact hr) hv
      (Runge.packet_contDiff A k 0).continuous x
    intro y hy
    have hmem : x-y ∈ closedBall x r := by
      rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
      simpa [mem_closedBall] using hg.weight_support hr hy
    rw [heq hmem,norm_sub_rev]
    exact (ha _ hmem).le
  have hbound := norm_le_norm_sub_add (Runge.conv (weight g) v x) (M * Runge.packet A k x)
  rw [norm_mul] at hbound
  rw [add_mul] at hsmall
  exact (not_le_of_gt hsmall)
    (hbound.trans (add_le_add hd (mul_le_mul_of_nonneg_left hzero.le (norm_nonneg M))))

/-- Tietze extension on the local product-norm ball, used only to
write whole-space convolutions. -/
lemma extend_local {K : Set (Point n)} (hK : IsClosed K) (hu : ContinuousOn u K) :
    ∃ v : Point n → ℂ, Continuous v ∧ Set.EqOn v u K := by
  let f : C(K, ℂ) := ⟨K.restrict u,hu.restrict⟩
  obtain ⟨v,hv⟩ := ContinuousMap.exists_restrict_eq hK f
  exact ⟨v,v.continuous,fun y hy => DFunLike.congr_fun hv ⟨y,hy⟩⟩

/-- Every relative limit point of the open zero set has a zero
neighborhood. The same radial test radius works for all nearby centers. -/
lemma local_zero (hn : 2 ≤ n) (hk : 0 < k) (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (he : HelmholtzEquation k u U)
    (a : Point n) (ha : a ∈ U)
    (hz : a ∈ closure (_root_.interior {y | u y = 0})) :
    a ∈ _root_.interior {y | u y = 0} := by
  obtain ⟨R,hR,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds ha)
  obtain ⟨w,hw,heq⟩ := extend_local isClosed_closedBall (hu.continuousOn.mono hb)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  let V := _root_.interior {y | u y = 0}
  let T := {y : Point n | euclidean (y - a) < r}
  have ht : IsOpen T :=
    isOpen_lt (econt.comp (continuous_id.sub continuous_const)) continuous_const
  have ha' : a ∈ T := by simpa [T,ezero] using hr
  have hs : IsOpen (T ∩ V) := ht.inter isOpen_interior
  have hball (x : Point n) (hx : x ∈ T) : closedBall x r ⊆ closedBall a R := by
    refine closedBall_subset_closedBall' ?_
    rw [dist_eq_norm]
    have hlt : ‖x - a‖ < r := (norm_le_e _).trans_lt hx
    unfold r at *
    linarith
  have hs' : Silent r (T ∩ V) w := by
    refine ⟨hw, fun g hg x hx => ?_⟩
    exact zero_average hn hk hU hu he hr ((hball _ hx.1).trans hb) hw
      (heq.mono (hball _ hx.1)) (show x ∈ {y | u y = 0} from interior_subset hx.2) hg
  obtain ⟨x,hx⟩ := mem_closure_iff_nhds.mp hz T (ht.mem_nhds ha')
  have hnx : {y : Point n | euclidean (x - y) < r} ∈ 𝓝 a :=
    (isOpen_lt (econt.comp (continuous_const.sub continuous_id)) continuous_const).mem_nhds hx.1
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hnx, closedBall_mem_nhds a hR] with y hy hy'
  rw [← heq hy']
  exact hs'.vanish hr hs hx hy

/-- Weak unique continuation on an arbitrary open preconnected region. -/
theorem propagate (hn : 2 ≤ n) (hk : 0 < k) (hU : IsOpen U) (hc : IsPreconnected U)
    (hu : ContDiffOn ℝ 2 u U) (he : HelmholtzEquation k u U)
    (hz : (U ∩ _root_.interior {y | u y = 0}).Nonempty) :
    Set.EqOn u (fun _ => 0) U := by
  let V := _root_.interior {y | u y = 0}
  have hcov : U ⊆ V ∪ (closure V)ᶜ := by
    intro a ha
    by_cases h : a ∈ closure V
    · exact Or.inl (local_zero hn hk hU hu he a ha h)
    exact Or.inr h
  have hsub : U ⊆ V :=
    hc.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
      (Set.disjoint_compl_right_iff_subset.mpr subset_closure) hcov hz
  exact fun _ hx => (show V ⊆ {y | u y = 0} from interior_subset) (hsub hx)

end Continuation

variable {n : ℕ} {k : ℝ} {c : Configuration n} {u : Point n → ℂ}

/-- Exterior continuation from vanishing at all sufficiently large radii. -/
theorem exterior_propagate (hn : 2 ≤ n) (hk : 0 < k)
    (hu : ContDiffOn ℝ 2 u (exterior c))
    (he : HelmholtzEquation k u (exterior c))
    (hf : ∃ B : ℝ, ∀ x : Point n, B ≤ euclidean x → u x = 0) :
    Set.EqOn u (fun _ => 0) (exterior c) := by
  refine Continuation.propagate hn hk (exterior_open c)
    (Continuation.exterior_preconnected hn c) hu he ?_
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := exterior_far c
  let R := max B C + 1
  let x : Point n := R • (Interior.axis hn).val
  have hlen : euclidean x = |R| := by
    rw [show x = _ from rfl,escale,Beam.eunit (Interior.axis hn).property,mul_one]
  have hx : max B C < euclidean x := by
    rw [hlen]
    exact (lt_add_one _).trans_le (le_abs_self R)
  refine ⟨x,hC x ((le_max_right _ _).trans hx.le),?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  have hbx : B < euclidean x := (le_max_left _ _).trans_lt hx
  exact Filter.mem_of_superset ((isOpen_lt continuous_const econt).mem_nhds hbx)
    (fun y hy => hB y (le_of_lt hy))

end Conservation
end Passive
end
