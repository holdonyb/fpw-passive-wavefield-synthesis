import Passive.PhysJoin

/-! Uniform response budgets and synthesis by arbitrarily many weak shells. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

/-- c is a logarithmic bound for one plus the interior operator norm.
The nominal error e is measured in units of exp c. Both are additive
when more distant arrays are attached, independently of the desired clearance. -/
structure Attain (k : ℝ) (d : Point n) (H : Point n → ℂ) (c e : ℝ) : Prop where
  budget : 0 ≤ c
  error : 0 ≤ e
  small : Tendsto H (infinityE n) (𝓝 0)
  lift : ∀ B η : ℝ, 0 < B → 0 < η →
    ∃ (A : Rig n) (P : Driver A k), A.Remote B ∧ P.Exact ∧
      P.Cost B (Real.exp c - 1 + η) ∧ P.Realizes d H B (e * Real.exp c + η)

theorem smallChoice {F : ℝ → ℝ} (hc : Continuous F) {a : ℝ} (ha : F 0 < a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), F t ≤ a :=
  hc.continuousWithinAt.tendsto.eventually (eventually_le_nhds ha)

theorem joinSlack {c r e f η : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧
      let M := Real.exp c - 1 + t
      let N := Real.exp r - 1 + t
      let E := e * Real.exp c + t
      let F := f * Real.exp r + t
      t * (1+N) ≤ 1/2 ∧
      (M*(1+N)+N)*(1+2*(t*(1+N))) ≤ Real.exp (c+r) - 1 + η ∧
      M*(F+t)+E+F + (M*(1+N)+N)*(2*(t*(1+N))) ≤ (e+f)*Real.exp (c+r) + η := by
  let M t := Real.exp c - 1 + t
  let N t := Real.exp r - 1 + t
  let E t := e * Real.exp c + t
  let F t := f * Real.exp r + t
  apply Eventually.exists (f := 𝓝[>] (0:ℝ))
  refine Eventually.and self_mem_nhdsWithin ?_
  change ∀ᶠ t in 𝓝[>] (0:ℝ), t * (1+N t) ≤ 1/2 ∧
      (M t*(1+N t)+N t)*(1+2*(t*(1+N t))) ≤ Real.exp (c+r) - 1 + η ∧
      M t*(F t+t)+E t+F t + (M t*(1+N t)+N t)*(2*(t*(1+N t))) ≤ (e+f)*Real.exp (c+r) + η
  refine Eventually.and (smallChoice (F := fun t => t*(1+N t))
    (by unfold N; fun_prop) (by simp)) ?_
  refine Eventually.and (smallChoice (F := fun t =>
    (M t*(1+N t)+N t)*(1+2*(t*(1+N t)))) (by unfold M N; fun_prop) ?_)
    (smallChoice (F := fun t => M t*(F t+t)+E t+F t +
    (M t*(1+N t)+N t)*(2*(t*(1+N t)))) (by unfold M N E F; fun_prop) ?_)
  · unfold M N
    rw [Real.exp_add]
    linarith
  · have hi := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hr)
      (mul_nonneg he (Real.exp_pos c).le)
    unfold M N E F
    rw [Real.exp_add]
    linarith

variable {H J : Point n → ℂ} {d : Point n} {c r e f : ℝ}

theorem Attain.add (h : Attain k d H c e) (g : Attain k d J r f) :
    Attain k d (fun x => H x + J x) (c+r) (e+f) := by
  refine ⟨add_nonneg h.budget g.budget,add_nonneg h.error g.error,
    by simpa using h.small.add g.small,?_⟩
  intro B η hB hη
  obtain ⟨t,ht,hslack⟩ := joinSlack (c := c) (f := f) g.budget h.error hη
  obtain ⟨a,ha⟩ := farCriterion.mp (Metric.tendsto_nhds.mp g.small t ht)
  obtain ⟨A,P,hA,ep,hp,he⟩ := h.lift (max a B) t (hB.trans_le (le_max_right _ _)) ht
  obtain ⟨b,_,hb⟩ := A.enclosure
  obtain ⟨p,htail⟩ := P.tail _ ht
  let s := max B (max b p)
  have hs : B ≤ s := le_max_left _ _
  obtain ⟨T,Q,hT,eq,hq,hf⟩ := g.lift s t (hB.trans_le hs) ht
  have G : Gap A T s := ⟨fun i => (hb i).trans ((le_max_left b p).trans (le_max_right _ _)),hT⟩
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
    (fun x hx => htail x (((le_max_right b p).trans (le_max_right B _)).trans hx.le))
    hslack.1
  have hrem : A.Remote B := fun i =>
    (add_le_add_left (le_max_right a B) _).trans_lt (hA i)
  exact ⟨_,L,G.remote hrem hs,hl,hc.mono hslack.2.1,hw.mono hslack.2.2⟩

def idle (n : ℕ) : Rig n where
  J := Empty
  inst := inferInstance
  b := Empty.elim
  apart := fun i => i.elim

def idleBeam (n : ℕ) (k : ℝ) (v : (idle n).Input) : Beam (idle n) k where
  f := fun _ => 0
  edge := v
  smooth := fun _ _ => zeroReg
  trace := fun i => Empty.elim i
  out := zeroRad

def idleDriver (n : ℕ) (k : ℝ) : Driver (idle n) k where
  lift := idleBeam n k
  zero := fun _ _ => rfl
  zeroEdge := rfl
  tail := by
    intro δ hδ
    refine ⟨0,fun _ _ v w => ?_⟩
    change ‖(0:ℂ)-0‖ ≤ _
    rw [sub_zero,norm_zero]
    exact mul_nonneg hδ.le (norm_nonneg _)

theorem attainZero (k : ℝ) (d : Point n) : Attain k d (fun _ => 0) 0 0 := by
  refine ⟨le_rfl,le_rfl,tendsto_const_nhds,fun B η _ hη =>
    ⟨_,idleDriver n k,fun i => Empty.elim i,fun _ => rfl,?_,?_⟩⟩
  · intro x hx v w
    change ‖(0:ℂ)-0‖ ≤ _
    simpa using mul_nonneg hη.le (norm_nonneg (v-w))
  · intro x hx
    change ‖(0:ℂ)-0‖ ≤ _
    simpa using hη.le

theorem Attain.copies (h : Attain k d H c e) (N : ℕ) :
    Attain k d (fun x => (N:ℂ)*H x) (N*c) (N*e) := by
  induction N with
  | zero => simpa using attainZero k d
  | succ m ih =>
    simpa only [Nat.cast_succ,add_mul,one_mul] using (ih.add h)

def Weak (k : ℝ) (d : Point n) (H : Point n → ℂ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ τ : ℝ, 0 < τ → ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ h : ℝ, 0 < h → h < h₀ → ∀ B : ℝ, 0 < B →
    ∃ (A : Rig n) (L : Driver A k), A.Remote B ∧ L.Cost B (M*h) ∧ L.Defect τ ∧
      L.Realizes d (fun x => (h:ℂ) * H x) B (τ*h)

def Reach (k : ℝ) (d : Point n) (H : Point n → ℂ) : Prop := ∃ c : ℝ, Attain k d H c 0

theorem weakStep {t M τ : ℝ} (hM : 0 < M) (ht : 0 < t) (hτ : 0 < τ) (hs : τ ≤ 1/2)
    (h : Tendsto H (infinityE n) (𝓝 0))
    (w : ∀ B : ℝ, 0 < B →
      ∃ (A : Rig n) (L : Driver A k), A.Remote B ∧ L.Cost B (M*t) ∧ L.Defect τ ∧
        L.Realizes d (fun x => (t:ℂ) * H x) B (τ*t)) :
    Attain k d (fun x => (t:ℂ)*H x) (2*M*t) ((1+2*M)*τ*t) := by
  refine ⟨by positivity,by positivity,by simpa using h.const_mul (t:ℂ),?_⟩
  intro B η hB hη
  obtain ⟨A,L,ha,hc,hdef,he⟩ := w B hB
  obtain ⟨Q,eq,hm,hr⟩ := L.solve hτ.le hs (mul_pos hM ht).le hdef hc he
  refine ⟨A,Q,ha,eq,hm.mono ?_,hr.mono ?_⟩
  · have hle : 1+2*τ ≤ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left hle (mul_pos hM ht).le, Real.add_one_le_exp (2*M*t)]
  · have hle : 1 ≤ Real.exp (2*M*t) := Real.one_le_exp_iff.mpr (by positivity)
    have hn : 0 ≤ (1+2*M)*τ*t := by positivity
    linarith [mul_le_mul_of_nonneg_left hle hn]

theorem Weak.reach (hw : Weak k d H) (decay : Tendsto H (infinityE n) (𝓝 0)) :
    Reach k d H := by
  obtain ⟨M,hM,h⟩ := hw
  refine ⟨2*M,by positivity,le_rfl,decay,?_⟩
  intro B η hB hη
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
  have ha := (weakStep hM hp ht (min_le_left _ _) decay (hδ' _ hp hi)).copies N
  have hs (x : Point n) : (N:ℂ) * ((↑(1 / (N:ℝ)) : ℂ)*H x) = H x := by
    have hz : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp
  have hu (x : ℝ) : (N:ℝ)*(x*(1/(N:ℝ))) = x := by field_simp
  simp only [hs,hu] at ha
  obtain ⟨A,L,hA,hL,hc',he⟩ := ha.lift _ _ hB (half_pos hη)
  exact ⟨A,L,hA,hL,hc'.mono (by linarith),he.mono (by linarith)⟩

theorem reachZero (k : ℝ) (d : Point n) : Reach k d (fun _ => 0) :=
  ⟨0,attainZero k d⟩

theorem Reach.add (h : Reach k d H) (g : Reach k d J) :
    Reach k d (fun x => H x + J x) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨r,g⟩ := g
  exact ⟨c+r,by simpa using h.add g⟩

theorem Reach.sum {ι : Type*} (s : Finset ι) (W : ι → Point n → ℂ)
    (h : ∀ i ∈ s, Reach k d (W i)) : Reach k d (fun x => ∑ i ∈ s, W i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using reachZero k d
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Reach.response (h : Reach k d H) {B η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    ∃ (A : Rig n) (P : Driver A k), A.Remote B ∧ P.Exact ∧ P.Realizes d H B η := by
  obtain ⟨_,h⟩ := h
  obtain ⟨A,P,hA,hp,_,he⟩ := h.lift _ _ hB hη
  exact ⟨A,P,hA,hp,by simpa using he⟩

end Layer
end Physical
end Passive
end
