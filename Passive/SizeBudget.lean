import Passive.RigidLayer

/-! Exact correction and addition with a fixed positive radius throughout all layers. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Size
open Physical Physical.Layer
open Cavity Conservation Conservation.Outer Boundary Sharp Closure Equal
variable {n : ℕ} {k : ℝ}

variable {ρ : ℝ} {H J : Point n → ℂ} {d : Point n} {c r e f : ℝ}

/-- At this fixed radius the cost bound survives any finite number of joins.
The observation window and minimum clearance may be chosen last. -/
structure Budget (ρ k : ℝ) (d : Point n) (H : Point n → ℂ) (c e : ℝ) : Prop where
  budget : 0 ≤ c
  error : 0 ≤ e
  small : Tendsto H (infinityE n) (𝓝 0)
  lift : ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B →
    ∃ (A : Rig n) (P : Driver A k), Spaced A ρ B ∧ A.Remote B ∧ P.Exact ∧
      P.Cost B (Real.exp c - 1 + η) ∧ P.Realizes d H B (e * Real.exp c + η)

theorem Budget.add (h : Budget ρ k d H c e) (g : Budget ρ k d J r f) :
    Budget ρ k d (fun x => H x + J x) (c+r) (e+f) := by
  refine ⟨add_nonneg h.budget g.budget,add_nonneg h.error g.error,
    by simpa using h.small.add g.small,?_⟩
  intro η hη
  obtain ⟨t,ht,hslack⟩ := joinSlack (c := c) (f := f) g.budget h.error hη
  intro B hB
  have hp₁ := h.lift t ht
  have hp₂ := g.lift t ht
  obtain ⟨a,ha⟩ := farCriterion.mp (Metric.tendsto_nhds.mp g.small t ht)
  obtain ⟨A,P,hs₁,hA,ep,hp,he⟩ := hp₁ (max a B) (hB.trans_le (le_max_right _ _))
  obtain ⟨b,_,hb⟩ := A.enclosure
  obtain ⟨p,htail⟩ := P.tail _ ht
  let s := max B (max (b+B) p)
  have hsep : b+B ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hs : B ≤ s := le_max_left _ _
  obtain ⟨T,Q,hs₂,hT,eq,hq,hf⟩ := hp₂ s (hB.trans_le hs)
  have G : Gap A T s := ⟨fun i => (hb i).trans (by linarith),hT⟩
  have hM := add_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr h.budget)) ht.le
  have hN := add_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr g.budget)) ht.le
  have hp' : P.Cost B (Real.exp c - 1 + t) :=
    fun x hx => hp x (hx.trans (le_max_right _ _))
  have he' : P.Realizes d H B (e*Real.exp c+t) :=
    fun x hx => he x (hx.trans (le_max_right _ _))
  have hj (i : A.J) (u : Sph n) : ‖J (rim (A.b i) u.val)‖ ≤ t := by
    have hy := hA i
    have hr : a ≤ euclidean (rim (A.b i) u.val) := by
      have hz := etris (A.b i).center (rim (A.b i) u.val) 0
      rw [sub_zero,sub_zero,ecomm,onrim] at hz
      linarith [le_max_left a B]
    simpa only [dist_zero_right] using (ha _ hr).le
  have hfn := add_nonneg (mul_nonneg g.error (Real.exp_pos r).le) ht.le
  obtain ⟨L,hl,hc,hw⟩ := G.joined hN hq hM hp' ep eq hs ht.le hfn he' hf hj
    (fun x hx => htail x (((le_max_right (b+B) p).trans (le_max_right B _)).trans hx.le))
    hslack.1
  have hrem : A.Remote B := fun i =>
    (add_le_add_left (le_max_right a B) _).trans_lt (hA i)
  refine ⟨_,L,?_,G.remote hrem hs,hl,hc.mono hslack.2.1,hw.mono hslack.2.2⟩
  exact spaced_union G hb hsep (hs₁.mono (le_max_right _ _)) (hs₂.mono hs)

theorem idle_budget (ρ k : ℝ) (d : Point n) : Budget ρ k d (fun _ => 0) 0 0 := by
  refine ⟨le_rfl,le_rfl,tendsto_const_nhds,fun η hη =>
    fun B _ =>
    ⟨_,idleDriver n k,⟨fun i => Empty.elim i,fun i => Empty.elim i⟩,fun i => Empty.elim i,fun _ => rfl,?_,?_⟩⟩
  · intro x hx v w
    change ‖(0:ℂ)-0‖ ≤ _
    simpa using mul_nonneg hη.le (norm_nonneg (v-w))
  · intro x hx
    change ‖(0:ℂ)-0‖ ≤ _
    simpa using hη.le

theorem Budget.copies (h : Budget ρ k d H c e) (N : ℕ) :
    Budget ρ k d (fun x => (N:ℂ)*H x) (N*c) (N*e) := by
  induction N with
  | zero => simpa using idle_budget ρ k d
  | succ m ih =>
    simpa only [Nat.cast_succ,add_mul,one_mul] using (ih.add h)

def Achievable (ρ k : ℝ) (d : Point n) (H : Point n → ℂ) : Prop := ∃ c : ℝ, Budget ρ k d H c 0

theorem weak_step {t M τ : ℝ} (hM : 0 < M) (ht : 0 < t) (hτ : 0 < τ) (hs : τ ≤ 1/2)
    (h : Tendsto H (infinityE n) (𝓝 0))
    (w : ∀ B : ℝ, 0 < B →
      ∃ (A : Rig n) (L : Driver A k), Spaced A ρ B ∧ A.Remote B ∧ L.Cost B (M*t) ∧ L.Defect τ ∧
        L.Realizes d (fun x => (t:ℂ) * H x) B (τ*t)) :
    Budget ρ k d (fun x => (t:ℂ)*H x) (2*M*t) ((1+2*M)*τ*t) := by
  refine ⟨by positivity,by positivity,by simpa using h.const_mul (t:ℂ),?_⟩
  intro η hη B hB
  obtain ⟨A,L,hg,ha,hc,hdef,he⟩ := w B hB
  obtain ⟨Q,eq,hm,hr⟩ := L.solve hτ.le hs (mul_pos hM ht).le hdef hc he
  refine ⟨A,Q,hg,ha,eq,hm.mono ?_,hr.mono ?_⟩
  · have hle : 1+2*τ ≤ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left hle (mul_pos hM ht).le, Real.add_one_le_exp (2*M*t)]
  · have hle : 1 ≤ Real.exp (2*M*t) := Real.one_le_exp_iff.mpr (by positivity)
    have hn : 0 ≤ (1+2*M)*τ*t := by positivity
    linarith [mul_le_mul_of_nonneg_left hle hn]

theorem Weak.reach (hw : Weak ρ k d H) (decay : Tendsto H (infinityE n) (𝓝 0)) :
    Achievable ρ k d H := by
  obtain ⟨M,hM,h⟩ := hw
  refine ⟨2*M,by positivity,le_rfl,decay,?_⟩
  intro η hη
  have hc : 0 < (1+2*M)*Real.exp (2*M) := by positivity
  let τ := min (1/2) ((η/2)/((1+2*M)*Real.exp (2*M)))
  have ht : 0 < τ := lt_min (by norm_num) (div_pos (half_pos hη) hc)
  have hsmall : (1+2*M)*τ*Real.exp (2*M) ≤ η/2 := by
    rw [mul_right_comm]
    exact (le_div_iff₀' hc).mp (min_le_right _ _)
  obtain ⟨δ,hδ,hδ'⟩ := h τ ht
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / δ)
  have hn : 0 < (N:ℝ) := (one_div_pos.mpr hδ).trans hN
  have hi : 1/(N:ℝ) < δ := (div_lt_iff₀' hn).mpr ((div_lt_iff₀ hδ).mp hN)
  have hp := one_div_pos.mpr hn
  have ha := (weak_step hM hp ht (min_le_left _ _) decay (hδ' _ hp hi)).copies N
  have hs (x : Point n) : (N:ℂ) * ((↑(1 / (N:ℝ)) : ℂ)*H x) = H x := by
    have hz : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp
  have hu (x : ℝ) : (N:ℝ)*(x*(1/(N:ℝ))) = x := by field_simp
  simp only [hs,hu] at ha
  intro B hB
  obtain ⟨A,L,hg,hA,hL,hc',he⟩ := ha.lift _ (half_pos hη) B hB
  exact ⟨A,L,hg,hA,hL,hc'.mono (by linarith),he.mono (by linarith)⟩

theorem zero_achievable (ρ k : ℝ) (d : Point n) : Achievable ρ k d (fun _ => 0) :=
  ⟨0,idle_budget ρ k d⟩

theorem Achievable.add (h : Achievable ρ k d H) (g : Achievable ρ k d J) :
    Achievable ρ k d (fun x => H x + J x) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨r,g⟩ := g
  exact ⟨c+r,by simpa using h.add g⟩

theorem Achievable.sum {ι : Type*} (s : Finset ι) (W : ι → Point n → ℂ)
    (h : ∀ i ∈ s, Achievable ρ k d (W i)) : Achievable ρ k d (fun x => ∑ i ∈ s, W i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_achievable ρ k d
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Size
end Passive
end
