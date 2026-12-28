import Passive.SizeRemote
import Passive.HoleRadius

/-! Two-way interaction of an arbitrary prescribed inner array and identical outer balls. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Equal
open Physical Physical.Layer Size
variable {n : ℕ} {k : ℝ}

open Cavity
variable {A T : Rig n} {s b R ε : ℝ} {d : Point n} {K J L : Set (Point n)}
variable {F : Point n → ℂ} {W : Beam A k}

/-- Retain A exactly. Any additional balls must be at distance greater than
R from the origin and from all other balls, with radius a. -/
def Adds (A : Rig n) (a R : ℝ) (c : Configuration n) : Prop :=
  (∀ i, A.b i ∈ c.balls) ∧ ∀ p ∈ c.balls, (∃ i, A.b i = p) ∨
    (R + p.radius < euclidean p.center ∧ p.radius = a ∧
      ∀ q ∈ c.balls, p ≠ q → R + p.radius + q.radius < euclidean (p.center-q.center))

lemma adds_union {a t : ℝ} (G : Gap A T s) (hR : R ≤ s) (ht : Spaced T a s)
    (he : A.Enclosed t) (hs : t+R ≤ s) :
    Adds A a R G.union.config := by
  refine ⟨(gap_keeps G hR).1,?_⟩
  intro p hp
  obtain ⟨i,rfl⟩ := G.union.memConfig.mp hp
  cases i with
  | inl j => exact .inl ⟨j,rfl⟩
  | inr j =>
    refine .inr ⟨lt_of_le_of_lt (add_le_add_left hR _) (G.outer j),ht.1 j,?_⟩
    intro q hq hne
    obtain ⟨i,rfl⟩ := G.union.memConfig.mp hq
    cases i with
    | inl i =>
      rw [ecomm,add_right_comm]
      exact cross_gap G he hs i j
    | inr i => exact (ht.mono hR).2 _ _ (fun e => hne (congrArg T.b e))

theorem common_coupling (hn : 2 ≤ n) (hk : 0 < k)
    (hc : A.config.clearance K b) (hK : K ⊆ J) (hJ : IsCompact J)
    (hz : J ⊆ A.zone) (hj : J ⊆ L) (hL : Fits A L)
    (hF : Cancels F W) (hf : RemoteCommon k d L F) (he : 0 < ε) :
    ∀ u : ℝ, 0 < u → ∀ R : ℝ,
    ∃ (T : Rig n) (s : ℝ) (G : Gap A T s), Adds A u R G.union.config ∧
      G.union.config.clearance K b ∧ J ⊆ G.union.zone ∧
      ∀ x ∈ J, ‖Finish.total (driver G.union hn hk) d x - (F x + W.f x)‖ < ε := by
  obtain ⟨M,hM,hp⟩ := compact_bound A hn hk hJ hz
  let e := (ε/3)/(M+1)
  have he' : 0 < e := by unfold e; positivity
  have heq : (M+1)*e = ε/3 := mul_div_cancel₀ _ (by positivity)
  intro u hu R
  obtain ⟨N,hN,hQ⟩ := hf u hu e he'
  have h₁ : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ*(1+N) ≤ 1/2 :=
    smallChoice (F := fun t => t*(1+N)) (by fun_prop) (by norm_num)
  have h₂ : ∀ᶠ δ in 𝓝[>] (0:ℝ), (M*(1+N)+N)*(2*(δ*(1+N))) ≤ ε/3 :=
    smallChoice (F := fun t => (M*(1+N)+N)*(2*(t*(1+N)))) (by fun_prop)
      (by simpa using (show 0 < ε/3 by positivity))
  have h₀ : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hs,hb⟩ := (h₀.and
    (h₁.and h₂)).exists
  let P := driver A hn hk
  obtain ⟨t,ht⟩ := P.tail _ hδ
  obtain ⟨a,ha,hA⟩ := A.enclosure
  obtain ⟨B,hB,hJ'⟩ := ebound hJ
  let s := max (max t a) (max (a+R) (B+b))
  have ht' : t ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have ha' : a ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  have har : a+R ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hR : R ≤ s := by linarith
  have hB' : B+b ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨T,Q,hc',hr,hq,hN',hu⟩ := hQ s (ha.trans_le ha')
  let G : Gap A T s := ⟨fun i => (hA i).trans ha',hr⟩
  have hy (x : Point n) (hx : x ∈ J) : euclidean x + b ≤ s :=
    (add_le_add_left (hJ' x hx) _).trans hB'
  have hx' (x : Point n) (hx : x ∈ J) : euclidean x ≤ s :=
    (le_add_of_nonneg_right hc.1.le).trans (hy x hx)
  refine ⟨T,s,G,adds_union G hR hc' hA har,gap_clear G hc (fun x hx => hy x (hK hx)),
    gap_zone G hz hx',fun x hx => ?_⟩
  refine lt_of_le_of_lt (repair_close G hn hk (P := P) (Q := Q) hM.le hp hN.le hN'
    (driver_exact _ _ _) hq (le_of_lt hδ) hs
    (fun y hy' => ht y (ht'.trans hy'.le)) hz hx' hj hL hF he'.le hu x hx) ?_
  linarith
end Equal
end Passive
end
