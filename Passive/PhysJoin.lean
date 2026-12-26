import Passive.PhysRepair

/-! Joining a distant outer array to an inner array with trace compensation. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

/-- A sphere of radius s encloses one array and separates it from the next. -/
structure Gap (A T : Rig n) (s : ℝ) : Prop where
  inner : A.Enclosed s
  outer : T.Remote s

namespace Gap

variable {A T : Rig n} {s B : ℝ} (G : Gap A T s)

theorem inside (G : Gap A T s) (i : A.J) (u : Sph n) :
    euclidean (rim (A.b i) u.val) ≤ s := (rimBound _ _).trans (G.inner i)

theorem beyond (G : Gap A T s) (j : T.J) (u : Sph n) :
    s < euclidean (rim (T.b j) u.val) := by
  have h := etris (T.b j).center (rim (T.b j) u.val) 0
  rw [sub_zero,sub_zero,ecomm,onrim] at h
  linarith [G.outer j]

theorem farMem (G : Gap A T s) {x : Point n} (hx : s < euclidean x) : x ∈ A.zone := by
  intro i
  exact lt_of_lt_of_le (by linarith [G.inner i]) (elower x (A.b i).center)

theorem cut (G : Gap A T s) (i : A.J) (j : T.J) :
    (A.b i).radius + (T.b j).radius < euclidean ((A.b i).center - (T.b j).center) := by
  rw [ecomm]
  exact lt_of_lt_of_le (by linarith [G.inner i,G.outer j]) (elower _ _)

def union (G : Gap A T s) : Rig n where
  J := A.J ⊕ T.J
  inst := inferInstance
  b := Sum.elim A.b T.b
  apart := by
    rintro (i|i) (j|j) hij
    · exact A.apart i j fun he => hij (congrArg Sum.inl he)
    · exact G.cut i j
    · rw [ecomm,add_comm]
      exact G.cut j i
    · exact T.apart i j fun he => hij (congrArg Sum.inr he)

theorem remote (G : Gap A T s) (h : A.Remote B) (hb : B ≤ s) : G.union.Remote B := by
  rintro (i|i)
  · exact h i
  · exact lt_of_le_of_lt (add_le_add_left hb _) (G.outer i)

theorem subA (G : Gap A T s) : G.union.zone ⊆ A.zone :=
  fun _ h i => h (.inl i)

theorem subT (G : Gap A T s) : G.union.zone ⊆ T.zone :=
  fun _ h i => h (.inr i)

def readT (G : Gap A T s) (V : Beam T k) : A.Input :=
  fun i => ⟨fun u => V.f (rim (A.b i) u.val),by
    apply continuous_iff_continuousAt.mpr
    intro u
    have hu := T.controls G.outer (G.inside i u)
    exact (V.smooth _ hu).smooth.continuousAt.comp
      (f := fun v : Sph n => rim (A.b i) v.val)
      ((rimCont _).comp continuous_subtype_val).continuousAt⟩

def readA (G : Gap A T s) (U : Beam A k) : T.Input :=
  fun i => ⟨fun u => U.f (rim (T.b i) u.val),by
    apply continuous_iff_continuousAt.mpr
    intro u
    have hu := G.farMem (G.beyond i u)
    exact (U.smooth _ hu).smooth.continuousAt.comp
      (f := fun v : Sph n => rim (T.b i) v.val)
      ((rimCont _).comp continuous_subtype_val).continuousAt⟩

def merge (G : Gap A T s) (U : Beam A k) (V : Beam T k) : Beam G.union k where
  f := fun x => U.f x + V.f x
  edge := Sum.elim (U.edge + G.readT V) (G.readA U + V.edge)
  smooth := fun x hx => (U.smooth x (G.subA hx)).add (V.smooth x (G.subT hx))
  trace := by
    rintro (i|j) u
    · exact ((U.trace i u).mono_left (nhdsWithin_mono _ G.subA)).add
        (V.smooth _ (T.controls G.outer (G.inside i u))).smooth.continuousAt.continuousWithinAt
    · exact ((U.smooth _ (G.farMem (G.beyond j u))).smooth.continuousAt.continuousWithinAt
        (s := G.union.zone)).tendsto.add
        ((V.trace j u).mono_left (nhdsWithin_mono _ G.subT))
  out := U.out.add V.out

def left (G : Gap A T s) (v : G.union.Input) : A.Input := fun i => v (.inl i)
def right (G : Gap A T s) (v : G.union.Input) : T.Input := fun i => v (.inr i)

theorem leftDiff (G : Gap A T s) (v w : G.union.Input) :
    ‖G.left v - G.left w‖ ≤ ‖v-w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (v-w) (.inl i)

theorem rightDiff (G : Gap A T s) (v w : G.union.Input) :
    ‖G.right v - G.right w‖ ≤ ‖v-w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (v-w) (.inr i)

variable (P : Driver A k) (Q : Driver T k) {M N e f δ : ℝ}

/-- The outer response is inserted first. The inner boundary data cancels
its full trace on the inner array, before the remaining defect is solved. -/
def adjust (G : Gap A T s) (Q : Driver T k) (v : G.union.Input) : A.Input :=
  G.left v - G.readT (Q.lift (G.right v))

theorem readTZero (G : Gap A T s) (Q : Driver T k) : G.readT (Q.lift 0) = 0 := by
  funext i
  ext u : 1
  exact Q.zero _ (T.controls G.outer (G.inside i u))

theorem readAZero (G : Gap A T s) (P : Driver A k) : G.readA (P.lift 0) = 0 := by
  funext i
  ext u : 1
  exact P.zero _ (G.farMem (G.beyond i u))

theorem adjustZero (G : Gap A T s) (Q : Driver T k) : G.adjust Q 0 = 0 := by
  change (0 : A.Input) - G.readT (Q.lift 0) = 0
  rw [G.readTZero,sub_zero]

theorem adjustBound (G : Gap A T s) {Q : Driver T k} (hN : 0 ≤ N) (hq : Q.Cost s N)
    (v w : G.union.Input) : ‖G.adjust Q v - G.adjust Q w‖ ≤ (1+N)*‖v-w‖ := by
  have h : ‖G.readT (Q.lift (G.right v)) - G.readT (Q.lift (G.right w))‖ ≤ N*‖v-w‖ := by
    apply A.inputBound (by positivity)
    intro i u
    exact (hq _ (G.inside i u) (G.right v) (G.right w)).trans
      (mul_le_mul_of_nonneg_left (G.rightDiff v w) hN)
  unfold adjust
  rw [sub_sub_sub_comm,add_mul,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add (G.leftDiff v w) h)

theorem sumLip {a b c d : ℂ} {p q : ℝ}
    (h : ‖a-b‖ ≤ p) (h' : ‖c-d‖ ≤ q) : ‖(a+c)-(b+d)‖ ≤ p+q := by
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add h h')

def combine (G : Gap A T s) (P : Driver A k) (Q : Driver T k)
    (hN : 0 ≤ N) (hq : Q.Cost s N) : Driver G.union k where
  lift := fun v => G.merge (P.lift (G.adjust Q v)) (Q.lift (G.right v))
  zero := by
    intro x hx
    change (P.lift (G.adjust Q 0)).f x + (Q.lift 0).f x = 0
    rw [G.adjustZero,P.zero x (G.subA hx),Q.zero x (G.subT hx),add_zero]
  zeroEdge := by
    change Sum.elim ((P.lift (G.adjust Q 0)).edge + G.readT (Q.lift 0))
      (G.readA (P.lift (G.adjust Q 0)) + (Q.lift 0).edge) = _
    rw [G.adjustZero,P.zeroEdge,Q.zeroEdge,G.readTZero,G.readAZero,zero_add,zero_add]
    funext i
    cases i <;> rfl
  tail := by
    intro ε hε
    have hp : 0 < 1+N := by positivity
    obtain ⟨a,ha⟩ := P.tail _ (div_pos (half_pos hε) hp)
    obtain ⟨b,hb⟩ := Q.tail _ (half_pos hε)
    refine ⟨max a b,fun x hx v w => ?_⟩
    have h₁ := (ha x ((le_max_left _ _).trans hx) (G.adjust Q v) (G.adjust Q w)).trans
      (mul_le_mul_of_nonneg_left (G.adjustBound hN hq v w) (div_pos (half_pos hε) hp).le)
    have h₂ := (hb x ((le_max_right _ _).trans hx) (G.right v) (G.right w)).trans
      (mul_le_mul_of_nonneg_left (G.rightDiff v w) (half_pos hε).le)
    rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'] at h₁
    exact (sumLip h₁ h₂).trans_eq (by rw [← add_mul,add_halves])

theorem combineCost (G : Gap A T s) {P : Driver A k} {Q : Driver T k}
    (hN : 0 ≤ N) (hq : Q.Cost s N) (hM : 0 ≤ M) (hp : P.Cost B M) (hB : B ≤ s) :
    (G.combine P Q hN hq).Cost B (M*(1+N)+N) := by
  intro x hx v w
  have h₁ := (hp x hx (G.adjust Q v) (G.adjust Q w)).trans
    (mul_le_mul_of_nonneg_left (G.adjustBound hN hq v w) hM)
  have h₂ := (hq x (hx.trans hB) (G.right v) (G.right w)).trans
    (mul_le_mul_of_nonneg_left (G.rightDiff v w) hN)
  rw [add_mul,mul_assoc]
  exact sumLip h₁ h₂

theorem remaining (G : Gap A T s) {P : Driver A k} {Q : Driver T k}
    (hN : 0 ≤ N) (hq : Q.Cost s N) (ep : P.Exact) (eq : Q.Exact)
    (v : G.union.Input) :
    (G.combine P Q hN hq).residual v =
      Sum.elim (0 : A.Input) (-G.readA (P.lift (G.adjust Q v))) := by
  funext i
  cases i with
  | inl i =>
    change G.left v i - ((P.lift (G.adjust Q v)).edge + G.readT (Q.lift (G.right v))) i = 0
    rw [ep,adjust,sub_add_cancel,sub_self]
  | inr j =>
    change G.right v j - (G.readA (P.lift (G.adjust Q v)) + (Q.lift (G.right v)).edge) j =
      -G.readA (P.lift (G.adjust Q v)) j
    rw [eq,Pi.add_apply,add_comm,sub_add_cancel_left]

theorem combineDefect (G : Gap A T s) {P : Driver A k} {Q : Driver T k}
    (hN : 0 ≤ N) (hq : Q.Cost s N) (ep : P.Exact) (eq : Q.Exact)
    (hδ : 0 ≤ δ) (ht : ∀ x, s < euclidean x → ∀ v w,
      ‖(P.lift v).f x - (P.lift w).f x‖ ≤ δ * ‖v - w‖) :
    (G.combine P Q hN hq).Defect (δ*(1+N)) := by
  intro v w
  rw [G.remaining hN hq ep eq,G.remaining hN hq ep eq]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  rintro (i|j)
  · change ‖(0 : Density n) - 0‖ ≤ _
    rw [sub_zero,norm_zero]
    positivity
  · change ‖(-G.readA (P.lift (G.adjust Q v)) j) - (-G.readA (P.lift (G.adjust Q w)) j)‖ ≤ _
    rw [neg_sub_neg,norm_sub_rev,mul_assoc]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro u
    exact (ht _ (G.beyond j u) _ _).trans
      (mul_le_mul_of_nonneg_left (G.adjustBound hN hq v w) hδ)

theorem combineRealizes (G : Gap A T s) {P : Driver A k} {Q : Driver T k}
    {d : Point n} {H J : Point n → ℂ}
    (hN : 0 ≤ N) (hq : Q.Cost s N) (hM : 0 ≤ M) (hp : P.Cost B M)
    (hB : B ≤ s) (hδ : 0 ≤ δ) (hf : 0 ≤ f)
    (he₁ : P.Realizes d H B e) (he₂ : Q.Realizes d J s f)
    (hJ : ∀ i u, ‖J (rim (A.b i) (u : Sph n).val)‖ ≤ δ) :
    (G.combine P Q hN hq).Realizes d (fun x => H x + J x) B (M*(f+δ)+e+f) := by
  let v := G.union.input k d
  let U := Q.lift (T.input k d)
  have hr : ‖G.readT U‖ ≤ f+δ := by
    apply A.inputBound (by positivity)
    intro i u
    exact (norm_le_norm_sub_add _ (J (rim (A.b i) u.val))).trans
      (add_le_add (he₂ _ (G.inside i u)) (hJ i u))
  have hv : ‖G.adjust Q v - A.input k d‖ ≤ f+δ := by
    change ‖A.input k d - G.readT U - A.input k d‖ ≤ f+δ
    rwa [sub_right_comm,sub_self,zero_sub,norm_neg]
  intro x hx
  have h₁ := (hp x hx (G.adjust Q v) (A.input k d)).trans (mul_le_mul_of_nonneg_left hv hM)
  have hu := (norm_sub_le_norm_sub_add_norm_sub _ ((P.lift (A.input k d)).f x) _).trans
    (add_le_add h₁ (he₁ x hx))
  exact sumLip hu (he₂ x (hx.trans hB))

theorem joined (G : Gap A T s) {P : Driver A k} {Q : Driver T k}
    {d : Point n} {H J : Point n → ℂ}
    (hN : 0 ≤ N) (hq : Q.Cost s N) (hM : 0 ≤ M) (hp : P.Cost B M)
    (ep : P.Exact) (eq : Q.Exact) (hB : B ≤ s) (hδ : 0 ≤ δ) (hf : 0 ≤ f)
    (he₁ : P.Realizes d H B e) (he₂ : Q.Realizes d J s f)
    (hJ : ∀ i u, ‖J (rim (A.b i) (u : Sph n).val)‖ ≤ δ)
    (ht : ∀ x, s < euclidean x → ∀ v w,
      ‖(P.lift v).f x - (P.lift w).f x‖ ≤ δ * ‖v - w‖)
    (hs : δ*(1+N) ≤ 1/2) :
    ∃ L : Driver G.union k, L.Exact ∧
      L.Cost B ((M*(1+N)+N) * (1+2*(δ*(1+N)))) ∧
      L.Realizes d (fun x => H x + J x) B
        (M*(f+δ)+e+f + (M*(1+N)+N)*(2*(δ*(1+N)))) :=
  (G.combine P Q hN hq).solve (by positivity) hs (by positivity)
    (G.combineDefect hN hq ep eq hδ ht) (G.combineCost hN hq hM hp hB)
    (G.combineRealizes hN hq hM hp hB hδ hf he₁ he₂ hJ)

end Gap

end Layer
end Physical
end Passive
end
