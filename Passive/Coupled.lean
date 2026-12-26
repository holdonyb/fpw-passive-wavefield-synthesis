import Passive.ArrayCoupling

/-! Preserving a prescribed inner array while making a second array arbitrarily distant. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Cavity
open Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

variable {A T : Rig n} {s b R ε : ℝ} {d : Point n} {K J L : Set (Point n)}
variable {F : Point n → ℂ} {W : Beam A k}

def Extends (A : Rig n) (R : ℝ) (C : Configuration n) : Prop :=
  (∀ i, A.b i ∈ C.balls) ∧
    ∀ a ∈ C.balls, (∃ i, A.b i = a) ∨ R + a.radius < euclidean a.center

lemma gap_keeps (G : Gap A T s) (hR : R ≤ s) : Extends A R G.union.config := by
  constructor
  · intro i
    exact G.union.memConfig.mpr ⟨Sum.inl i,rfl⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := G.union.memConfig.mp ha
    cases i with
    | inl i => exact .inl ⟨i,rfl⟩
    | inr i => exact .inr (lt_of_le_of_lt (add_le_add_left hR _) (G.outer i))

lemma gap_clear (G : Gap A T s) (hc : A.config.clearance K b)
    (hb : ∀ x ∈ K, euclidean x + b ≤ s) :
    G.union.config.clearance K b := by
  have ht := Finish.clearance hc.1 hb G.outer
  refine ⟨hc.1,?_⟩
  intro a ha x hx
  obtain ⟨i,rfl⟩ := G.union.memConfig.mp ha
  cases i with
  | inl i => exact hc.2 _ (A.memConfig.mpr ⟨i,rfl⟩) x hx
  | inr j => exact ht.2 _ (T.memConfig.mpr ⟨j,rfl⟩) x hx

lemma gap_zone (G : Gap A T s) (hz : J ⊆ A.zone) (hJ : ∀ x ∈ J, euclidean x ≤ s) :
    J ⊆ G.union.zone := by
  intro y hy i
  cases i with
  | inl j => exact hz hy j
  | inr j => exact T.controls G.outer (hJ y hy) j

theorem coupled (hn : 2 ≤ n) (hk : 0 < k)
    (hc : A.config.clearance K b) (hK : K ⊆ J) (hJ : IsCompact J)
    (hz : J ⊆ A.zone) (hj : J ⊆ L) (hL : Fits A L)
    (hF : Cancels F W) (hf : Distant k d L F) (R : ℝ) (he : 0 < ε) :
    ∃ (T : Rig n) (s : ℝ) (G : Gap A T s), Extends A R G.union.config ∧
      G.union.config.clearance K b ∧ J ⊆ G.union.zone ∧
      ∀ x ∈ J, ‖Finish.total (driver G.union hn hk) d x - (F x + W.f x)‖ < ε := by
  obtain ⟨M,hM,hp⟩ := compact_bound A hn hk hJ hz
  let e := (ε/3)/(M+1)
  have he' : 0 < e := by unfold e; positivity
  have heq : (M+1)*e = ε/3 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨N,hN,hQ⟩ := hf e he'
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
  let s := max (max t a) (max R (B+b))
  have ht' : t ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have ha' : a ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  have hR : R ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hB' : B+b ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨T,Q,hr,hq,hN',hu⟩ := hQ s (ha.trans_le ha')
  let G : Gap A T s := ⟨fun i => (hA i).trans ha',hr⟩
  have hy (x : Point n) (hx : x ∈ J) : euclidean x + b ≤ s :=
    (add_le_add_left (hJ' x hx) _).trans hB'
  have hx' (x : Point n) (hx : x ∈ J) : euclidean x ≤ s :=
    (le_add_of_nonneg_right hc.1.le).trans (hy x hx)
  refine ⟨T,s,G,gap_keeps G hR,gap_clear G hc (fun x hx => hy x (hK hx)),
    gap_zone G hz hx',fun x hx => ?_⟩
  refine lt_of_le_of_lt (repair_close G hn hk (P := P) (Q := Q) hM.le hp hN.le hN'
    (driver_exact _ _ _) hq (le_of_lt hδ) hs
    (fun y hy' => ht y (ht'.trans hy'.le)) hz hx' hj hL hF he'.le hu x hx) ?_
  linarith
end Cavity
end Passive
end
