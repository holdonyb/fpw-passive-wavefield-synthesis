import Passive.DistantFields

/-! Exact coupled trace control on a compact exterior set, with an unchanged inner array. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Cavity
open Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

variable {A T : Rig n} {s M N δ e : ℝ} {d : Point n} {K : Set (Point n)}

def Price (P : Driver A k) (K : Set (Point n)) (M : ℝ) :=
  ∀ x ∈ K, ∀ v w, ‖(P.lift v).f x - (P.lift w).f x‖ ≤ M * ‖v-w‖

variable (G : Gap A T s)

lemma price_combined {P : Driver A k} {Q : Driver T k}
    (hM : 0 ≤ M) (hp : Price P K M) (hN : 0 ≤ N) (hq : Q.Cost s N)
    (hK : ∀ x ∈ K, euclidean x ≤ s) :
    Price (G.combine P Q hN hq) K (M*(1+N)+N) := by
  intro x hx v w
  change ‖(P.lift (G.adjust Q v)).f x + (Q.lift (G.right v)).f x -
    ((P.lift (G.adjust Q w)).f x + (Q.lift (G.right w)).f x)‖ ≤ _
  rw [add_sub_add_comm,add_mul,mul_assoc M]
  apply (norm_add_le _ _).trans
  exact add_le_add ((hp x hx _ _).trans
    (mul_le_mul_of_nonneg_left (G.adjustBound hN hq v w) hM))
      ((hq x (hK x hx) _ _).trans (mul_le_mul_of_nonneg_left (G.rightDiff v w) hN))

def Cancels (F : Point n → ℂ) (W : Beam A k) :=
  ∀ i (u : Sph n), W.edge i u = -F (rim (A.b i) u.val)

def Fits (A : Rig n) (L : Set (Point n)) :=
  ∀ i (u : Sph n), rim (A.b i) u.val ∈ L

def Near (Q : Driver T k) (d : Point n) (L : Set (Point n)) (F : Point n → ℂ) (e : ℝ) :=
  ∀ x ∈ L, ‖planeWave k d x + (Q.lift (T.input k d)).f x - F x‖ ≤ e

variable {F : Point n → ℂ} {W : Beam A k} {L : Set (Point n)}

lemma adjust_close {Q : Driver T k} (hL : Fits A L) (hF : Cancels F W)
    (he : 0 ≤ e) (h : Near Q d L F e) :
    ‖G.adjust Q (G.union.input k d) - W.edge‖ ≤ e := by
  apply A.inputBound he
  intro i u
  let y := rim (A.b i) u.val
  change ‖(-planeWave k d y - (Q.lift (T.input k d)).f y) - W.edge i u‖ ≤ e
  rw [hF i u,neg_sub_left]
  change ‖-((Q.lift (T.input k d)).f y + planeWave k d y) - -F y‖ ≤ e
  rw [add_comm,neg_sub_neg,norm_sub_rev]
  exact h y (hL i u)

lemma raw_close (hn : 2 ≤ n) (hk : 0 < k) {P : Driver A k} {Q : Driver T k}
    (hM : 0 ≤ M) (hp : Price P K M) (hN : 0 ≤ N) (hq : Q.Cost s N) (ep : P.Exact)
    (hz : K ⊆ A.zone) (hK : K ⊆ L) (hL : Fits A L) (hF : Cancels F W)
    (he : 0 ≤ e) (h : Near Q d L F e) (x : Point n) (hx : x ∈ K) :
    ‖planeWave k d x + ((G.combine P Q hN hq).lift (G.union.input k d)).f x -
       (F x + W.f x)‖ ≤ (M+1)*e := by
  let v := G.union.input k d
  have ha := (hp x hx (G.adjust Q v) W.edge).trans
    (mul_le_mul_of_nonneg_left (adjust_close G hL hF he h) hM)
  have hb := trace_unique _ hn hk (P.lift W.edge) W (ep _) (hz hx)
  rw [hb] at ha
  change ‖planeWave k d x + ((P.lift (G.adjust Q v)).f x +
    (Q.lift (T.input k d)).f x) - (F x + W.f x)‖ ≤ _
  rw [add_comm ((P.lift _).f x),←add_assoc,add_mul,one_mul,add_comm (M*e)]
  exact Gap.sumLip (h x (hK hx)) ha

lemma repair_cost (hn : 2 ≤ n) (hk : 0 < k) {X : Rig n} {P : Driver X k}
    (hz : K ⊆ X.zone)
    (hM : 0 ≤ M) (hp : Price P K M) (hδ : 0 ≤ δ) (hs : δ ≤ 1/2)
    (ht : P.Defect δ) (v : X.Input) (hv : ‖v‖ ≤ 1) (x : Point n) (hx : x ∈ K) :
    ‖(lift X hn hk v).f x - (P.lift v).f x‖ ≤ M*(2*δ) := by
  obtain ⟨g,_,hg,_,hr⟩ := P.inverse hδ hs ht
  rw [lift_eq _ hn hk _ (hg v) (hz hx)]
  exact (hp x hx _ _).trans (mul_le_mul_of_nonneg_left
    ((hr v).trans (mul_le_of_le_one_right (by positivity) hv)) hM)

lemma repair_close (hn : 2 ≤ n) (hk : 0 < k) {P : Driver A k} {Q : Driver T k}
    (hM : 0 ≤ M) (hp : Price P K M) (hN : 0 ≤ N) (hq : Q.Cost s N)
    (ep : P.Exact) (eq : Q.Exact)
    (hδ : 0 ≤ δ) (hs : δ*(1+N) ≤ 1/2)
    (ht : ∀ x, s < euclidean x → ∀ v w,
      ‖(P.lift v).f x - (P.lift w).f x‖ ≤ δ * ‖v-w‖)
    (hz : K ⊆ A.zone) (hb : ∀ x ∈ K, euclidean x ≤ s)
    (hK : K ⊆ L) (hL : Fits A L) (hF : Cancels F W)
    (he : 0 ≤ e) (h : Near Q d L F e) (x : Point n) (hx : x ∈ K) :
    ‖Finish.total (driver G.union hn hk) d x - (F x + W.f x)‖ ≤
      (M*(1+N)+N)*(2*(δ*(1+N))) + (M+1)*e := by
  have hsub : K ⊆ G.union.zone := by
    intro y hy i
    cases i with
    | inl j => exact hz hy j
    | inr j => exact T.controls G.outer (hb y hy) j
  have hd := G.combineDefect hN hq ep eq hδ ht
  have hc := price_combined G hM hp hN hq hb
  have hr := repair_cost hn hk hsub (by positivity : 0 ≤ M*(1+N)+N) hc
    (by positivity) hs hd _ (G.union.inputNorm k d) x hx
  rw [Finish.exterior_eq _ _ (hsub hx)]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (planeWave k d x +
    ((G.combine P Q hN hq).lift (G.union.input k d)).f x) _).trans
  rw [add_sub_add_left_eq_sub]
  exact add_le_add hr (raw_close G hn hk hM hp hN hq ep hz hK hL hF he h x hx)
end Cavity
end Passive
end
