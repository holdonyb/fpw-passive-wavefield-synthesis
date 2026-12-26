import Passive.RadialCurrent
import Passive.LocalControl

/-! A quantitative obstruction on thick shells at every clearance. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Conservation
open Physical Physical.Layer
variable {n m : ℕ} {k : ℝ} {d : Point n} {K : Set (Point n)}

open Energy
variable {a b r : ℝ} {x : Point n} {u : Point n → ℂ} {c : Configuration n}

open scoped ComplexConjugate
open Closure

lemma twist_flux (v w : ℂ) : twist w v = ((2 * flux v w : ℝ):ℂ)*I := by
  apply Complex.ext <;> simp [twist,flux,Complex.mul_re,Complex.mul_im] <;> ring

lemma constant_flux (R : Radial n k) (hn : 2 ≤ n) (hr : 0 < r) :
    r^(n-1) * flux (R.f r) (deriv R.f r) = flux (R.f 1) (deriv R.f 1) := by
  have h := wronskian_eq R hn hr zero_lt_one
  simp only [wronskian,twist_flux,Complex.ofReal_one,one_pow,one_mul] at h
  have hi := congrArg Complex.im h
  simp [Complex.mul_im,Complex.mul_re] at hi
  rw [← Complex.ofReal_pow,Complex.ofReal_re] at hi
  linarith

lemma radial_pole (R : Radial n k) (hx : 0 < euclidean x) :
    radialFlux (pole R 0) x =
      euclidean x * flux (R.f (euclidean x)) (deriv R.f (euclidean x)) := by
  have hd := pole_d R (z := 0) (x := x) (by rwa [sub_zero]) x
  have hd' : dot (ray x) x = euclidean x := by
    rw [rayEval,← euclidean_sq]
    field_simp
  change flux (pole R 0 x) (D x (pole R 0) x) = _
  rw [hd,pole,sub_zero,hd',flux,mul_left_comm]
  simp [Complex.mul_im,flux]

theorem pole_one_sign (R : Radial n k) (hn : 2 ≤ n) (hk : 0 < k) :
    ∃ σ : ℝ, ∀ x : Point n, 0 < euclidean x → 0 < σ * radialFlux (pole R 0) x := by
  refine ⟨flux (R.f 1) (deriv R.f 1),fun x hx => ?_⟩
  rw [radial_pole R hx,← constant_flux R hn hx]
  have hne : flux (R.f (euclidean x)) (deriv R.f (euclidean x)) ≠ 0 := by
    intro hz
    exact outgoing_twist R hn hk hx (by rw [twist_flux,hz];simp)
  have hw := mul_pos (mul_pos (pow_pos hx (n-1)) hx) (sq_pos_of_ne_zero hne)
  linarith

def germ (u : Point n → ℂ) (x : Point n) : Point n × ℂ × (Fin n → ℂ) :=
  (x,u x,fun i => directionalDerivative i u x)

def signal (σ : ℝ) (z : Point n × ℂ × (Fin n → ℂ)) :=
  σ * ∑ i, z.1 i * flux z.2.1 (z.2.2 i)

lemma signal_germ (σ : ℝ) (u : Point n → ℂ) (x : Point n) :
    signal σ (germ u x) = σ * radialFlux u x := by
  rw [radial_sum]
  rfl

lemma signal_cont (σ : ℝ) :
    Continuous (signal σ : Point n × ℂ × (Fin n → ℂ) → ℝ) := by
  unfold signal flux
  fun_prop

lemma germ_cont {v : Point n → ℂ} (h : ∀ x ∈ K, ContDiffAt ℝ 2 v x) :
    ContinuousOn (germ v) K :=
  continuousOn_id.prodMk (ContinuousOn.prodMk (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (continuousOn_pi.mpr fun i x hx => (dir_c1 (h x hx) i).continuousAt.continuousWithinAt))

lemma germ_close {δ : ℝ} {v : Point n → ℂ}
    (h : CmError K (⟨u⟩ : JetField n 1) ⟨v⟩ δ) (hx : x ∈ K) :
    dist (germ u x) (germ v x) ≤ δ := by
  have h0 : ‖u x - v x‖ < δ := cm_error_controls_values h x hx
  rw [germ,germ,Prod.dist_eq,Prod.dist_eq]
  simp only [dist_self]
  refine max_le h.1.le (max_le ?_ ((dist_pi_le_iff h.1.le).mpr fun i => ?_))
  · rw [dist_eq_norm]
    exact h0.le
  · rw [dist_eq_norm]
    exact (h.2 ⟨[i],by simp⟩ x hx).le

lemma signal_stable {σ : ℝ} (hK : IsCompact K) {v : Point n → ℂ}
    (hv : ∀ x ∈ K, ContDiffAt ℝ 2 v x)
    (h : ∀ x ∈ K, 0 < σ * radialFlux v x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u, CmError K (⟨u⟩ : JetField n 1) ⟨v⟩ δ →
       ∀ x ∈ K, 0 < σ * radialFlux u x := by
  have hi : germ v '' K ⊆ {z | 0 < signal σ z} := by
    rintro _ ⟨x,hx,rfl⟩
    change 0 < signal σ (germ v x)
    rw [signal_germ]
    exact h x hx
  obtain ⟨δ,hδ,hs⟩ := (hK.image_of_continuousOn (germ_cont hv)).exists_cthickening_subset_open
    (isOpen_lt continuous_const (signal_cont σ)) hi
  refine ⟨δ,hδ,fun u hu x hx => ?_⟩
  rw [← signal_germ]
  exact hs (mem_cthickening_of_dist_le (germ u x) (germ v x) δ _
    (mem_image_of_mem _ hx) (germ_close hu hx))

/-- Even at order zero a thick shell tests the energy carried by a source in its hole. -/
theorem shell_value_gap (R : Radial n k) (hn : 2 ≤ n) (hk : 0 < k)
    (ha : 0 < a) (hab : a < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (c : Configuration n) (u : Point n → ℂ),
      shell n a b ⊆ exterior c → ContDiffOn ℝ 2 u (exterior c) →
      HelmholtzEquation k u (exterior c) → SoundSoft c u →
      ¬ ∀ x ∈ shell n a b, ‖u x - pole R 0 x‖ < ε := by
  obtain ⟨α,hα,hαb⟩ := exists_between hab
  obtain ⟨β,hβ,hβb⟩ := exists_between hαb
  let Ω := {x : Point n | euclidean x ∈ Ioo a b}
  have hopen : IsOpen Ω := isOpen_Ioo.preimage econt
  have h1 : shell n α β ⊆ Ω := fun _ h => ⟨hα.trans_le h.1,h.2.trans_lt hβb⟩
  have h2 : Ω ⊆ shell n a b := fun _ h => ⟨h.1.le,h.2.le⟩
  have reg (x : Point n) (hx : x ∈ Ω) : Regular k (pole R 0) x :=
    pole_regular R (by rw [sub_zero]; exact ha.trans hx.1)
  have hs : ContDiffOn ℝ 2 (pole R 0) Ω := fun x hx =>
    ((reg x hx).smooth.of_le (by exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffWithinAt
  obtain ⟨σ,hσ⟩ := pole_one_sign R hn hk
  have hK := shell_compact n α β
  obtain ⟨δ,hδ,hd⟩ := signal_stable (σ := σ) hK (v := pole R 0)
    (fun x hx => hs.contDiffAt (hopen.mem_nhds (h1 hx)))
    (fun x hx => hσ x (ha.trans (h1 hx).1))
  obtain ⟨ε,hε,he⟩ := interior_control hn hk 1 hK hopen h1 hδ
  refine ⟨ε,hε,fun C v hC hv hp hw hsmall => ?_⟩
  have hf := hv.mono (h2.trans hC)
  have hc := he v (pole R 0) hf (hf.of_le (by norm_num))
    (fun x hx => hp x (hC (h2 hx))) hs (hs.of_le (by norm_num))
    (fun x hx => (reg x hx).pde) (fun x hx => hsmall x (h2 hx))
  obtain ⟨x,hx,hbad⟩ := no_one_sign hn (ha.trans hα) hβ (h1.trans (h2.trans hC)) hv hp hw σ
  exact hbad.not_gt (hd v hc x hx)

theorem shell_obstruction_all_clearances (hn : 2 ≤ n) (hk : 0 < k) (ha : 0 < a) (hab : a < b) :
    let K := shell n a b
    K.Nonempty ∧ IsCompact K ∧ ¬ IsConnected Kᶜ ∧
    ∃ (f : Point n → ℂ) (Ω : Set (Point n)) (ε : ℝ),
      IsOpen Ω ∧ K ⊆ Ω ∧ ContDiffOn ℝ ∞ f Ω ∧ HelmholtzEquation k f Ω ∧
      0 < ε ∧ ∀ (c : ℝ) (d : Point n) (m : ℕ),
        ¬ Nonempty (SynthesisWitness n m k d K ⟨f⟩ ε c) := by
  obtain ⟨R⟩ := exists_radial hn hk
  obtain ⟨ε,hε,h⟩ := shell_value_gap R hn hk ha hab
  obtain ⟨hne,hK,hc,_⟩ := shell_obstruction hn hk ha hab
  let Ω := ({0}ᶜ : Set (Point n))
  have hΩ : shell n a b ⊆ Ω := by
    intro x hx h0
    have hl := ha.trans_le hx.1
    change x = 0 at h0
    rw [h0,ezero] at hl
    exact lt_irrefl _ hl
  have reg (x : Point n) (hx : x ∈ Ω) : Regular k (pole R 0) x :=
    pole_regular R (by rw [sub_zero]; exact epos hx)
  refine ⟨hne,hK,hc,pole R 0,Ω,ε,isOpen_compl_singleton,hΩ,
    fun x hx => (reg x hx).smooth.contDiffWithinAt,fun x hx => (reg x hx).pde,hε,?_⟩
  rintro b₀ v j ⟨w⟩
  let S := w.witness.solution
  refine h _ S.total (clearance_in_exterior w.witness.clearance)
    S.total_smooth ?_ S.sound_soft (fun x hx => synthesis_value_error w x hx)
  have he := S.total_helmholtz
  rw [w.fixed_incident.1] at he
  exact he

end Conservation
end Passive
end
