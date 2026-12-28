import Passive.FamilyBudget

/-! Translate the whole layer and multiply the outgoing profile by the incident phase. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Move
open Physical Physical.Layer
open Cavity
variable {n : ℕ} {k : ℝ}

open Equal Size
variable {ρ : ℝ}
variable {X : Type} [TopologicalSpace X] {d z : Point n} {b a B M ε : ℝ}
  {H : Point n → ℂ} {D : Rig n}

def carry (k : ℝ) (d z : Point n) (H : Point n → ℂ) (x : Point n) :=
  planeWave k d z * H (x-z)

lemma translate_space (h : Spaced D a B) (z : Point n) : Spaced (shift D z) a B := by
  refine ⟨h.1,fun i j hij => ?_⟩
  simpa only [shift,add_sub_add_left_eq_sub] using h.2 i j hij

lemma transfer (hn : 2 ≤ n) (hk : 0 < k) (P : Driver D k)
    (hp : P.Exact) (h : D.Remote (B+b)) (hc : P.Cost (B+b) M)
    (hv : P.Realizes d H (B+b) ε) (hz : euclidean z ≤ b) :
    (driver (shift D z) hn hk).Cost B M ∧
    (driver (shift D z) hn hk).Realizes d (carry k d z H) B ε := by
  have ht (x) (hx : euclidean x ≤ B) : euclidean (x-z) ≤ B+b :=
    by linarith [(le_abs_self _).trans (ediff x z)]
  have hy (x) (hx : euclidean x ≤ B) (g : D.Input) :
      (lift (shift D z) hn hk g).f x = (P.lift g).f (x-z) := by
    rw [shift_response hn hk _ _ ((shift D z).controls (shift_remote h hz) hx)]
    exact lift_eq D hn hk (P.lift g) (hp g) (D.controls h (ht _ hx))
  constructor
  · intro x hx v w
    change ‖(lift (shift D z) hn hk v).f x - (lift (shift D z) hn hk w).f x‖ ≤ _
    rw [hy x hx,hy x hx]
    exact hc _ (ht x hx) _ _
  intro x hx
  change ‖(lift (shift D z) hn hk ((shift D z).input k d)).f x - _‖ ≤ _
  rw [shift_incident hn hk _ _ ((shift D z).controls (shift_remote h hz) hx),
    lift_eq _ hn hk (P.lift _) (hp _) (D.controls h (ht x hx)),carry,← mul_sub,norm_mul,planeNorm,
    one_mul]
  exact hv _ (ht x hx)

def Mobile (ρ k : ℝ) (d : Point n) (H : X → Point n → ℂ) :=
  ∃ c, FamilyBudget ρ k d H c 0

lemma carry_mobile (hn : 2 ≤ n) (hk : 0 < k) (h : Achievable ρ k d H)
    {w : X → Point n} (hw : Continuous w) (hb : 0 ≤ b)
    (hs : ∀ t, euclidean (w t) ≤ b) :
    Mobile ρ k d (fun t => carry k d (w t) H) := by
  obtain ⟨c,h⟩ := h
  refine ⟨c,h.budget,?_,?_⟩
  · intro e he
    obtain ⟨C,hc⟩ := farCriterion.mp (Metric.tendsto_nhds.mp h.small _ he)
    refine ⟨C+b,fun t x hx => ?_⟩
    rw [carry,norm_mul,planeNorm,one_mul]
    have ht : C ≤ euclidean (x-w t) := le_trans (by linarith [hs t]) (elower _ _)
    simpa only [dist_zero_right] using (hc _ ht).le
  intro e he R hR
  have ha := h.lift e he
  obtain ⟨A,P,hg,hr,hp,hc,hv⟩ := ha (R+b) (by positivity)
  rw [zero_mul,zero_add] at hv
  refine ⟨_,_,shift_family hn hk A hw hs,fun t =>
    ⟨translate_space (hg.mono (le_add_of_nonneg_right hb)) _,
      shift_remote hr (hs t),Nat.zero_le _,transfer hn hk P hp hr hc hv (hs t)⟩⟩

lemma mobile_const (hn : 2 ≤ n) (hk : 0 < k) (h : Achievable ρ k d H) :
    Mobile ρ k d (fun _ : X => H) := by
  have ht := carry_mobile hn hk h (continuous_const (X := X) (y := (0:Point n)))
    (le_refl 0) (fun _ => ezero.le)
  have he : carry k d 0 H = H := by
    funext y
    simp [carry,planeWave,dot]
  simpa only [he] using ht

lemma Mobile.add (hn : 2 ≤ n) (hk : 0 < k) {F G : X → Point n → ℂ}
    (f : Mobile ρ k d F) (g : Mobile ρ k d G) :
    Mobile ρ k d (fun t x => F t x + G t x) := by
  obtain ⟨c,h⟩ := f
  obtain ⟨r,j⟩ := g
  exact ⟨c+r,h.add hn hk j⟩

lemma Mobile.sum (hn : 2 ≤ n) (hk : 0 < k) {ι : Type}
    (S : Finset ι) (V : ι → X → Point n → ℂ) (h : ∀ i ∈ S, Mobile ρ k d (V i)) :
    Mobile ρ k d (fun t x => ∑ i ∈ S, V i t x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using mobile_const (X := X) hn hk (zero_achievable ρ k d)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hn hk
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Move
end Passive
end
