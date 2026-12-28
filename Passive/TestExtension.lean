import Passive.OutsideScreen

/-! A bounded complex-linear extension of shell testing from local solutions to continuous data. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Size
open Physical Physical.Layer
open Cavity Conservation Conservation.Outer Boundary Sharp Closure Equal
variable {n : ℕ} {k : ℝ}
variable {a b : ℝ} {u v w : Point n → ℂ}

instance regionCompact (n : ℕ) (r : ℝ) : CompactSpace (region n r) :=
  isCompact_iff_compactSpace.mp (regcompact n r)

abbrev Window (n : ℕ) (b : ℝ) := C(region n (b+1),ℂ)

def Test (k b : ℝ) (v : Point n → ℂ) := ∀ x, euclidean x < b+1 → Regular k v x

def testSpace (n : ℕ) (k b : ℝ) : Submodule ℂ (Window n b) where
  carrier := {f | ∃ v, Test k b v ∧ ∀ x, f x = v x.val}
  zero_mem' := ⟨fun _ => 0,fun _ _ => zeroReg,fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨v,hv,hf⟩ ⟨w,hw,hg⟩
    exact ⟨fun x => v x + w x,fun x hx => (hv x hx).add (hw x hx),
      fun x => congrArg₂ (· + ·) (hf x) (hg x)⟩
  smul_mem' := by
    rintro z f ⟨v,hv,hf⟩
    exact ⟨_,fun x hx => (hv x hx).mul z,fun x => congrArg (z * ·) (hf x)⟩

lemma Test.shell_ok (h : Test k b v) (a : ℝ) : ShellSmooth a b v :=
  fun x hx => twice (h x (hx.2.trans_lt (lt_add_one _)))

lemma L_plus (ha : 0 < a) (hab : a < b) (hu : ShellSmooth a b u)
    (hv : Test k b v) (hw : Test k b w) :
    L a b u (fun x => v x + w x) = L a b u v + L a b u w := by
  rw [L,L,L,← integral_add (pair_integrable ha hab hu (hv.shell_ok a))
      (pair_integrable ha hab hu (hw.shell_ok a))]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ shell n a b
  · have hx' := hx.2.trans_lt (lt_add_one _)
    simp only [pairFlux,dplus (dif (hv x hx').smooth) (dif (hw x hx').smooth)]
    ring
  · simp [pairFlux,slope_vanishes ha hab hx]

lemma same_test (hn : 2 ≤ n) (hk : 0 < k) (ha : 0 < a) (hab : a < b)
    (hu : ShellSmooth a b u) (hv : Test k b v) (hw : Test k b w)
    (he : ∀ x, euclidean x ≤ b+1 → v x = w x) :
    L a b u v = L a b u w := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := L_local hn hk ha hab hu (isOpen_lt econt (continuous_const (y := b+1)))
    (fun _ hx => hx.2.trans_lt (lt_add_one _)) hε
  rw [dist_eq_norm]
  apply le_of_lt (h v w hv hw ?_)
  intro x hx
  rwa [he x (le_of_lt hx),sub_self,norm_zero]

theorem test_extension (hn : 2 ≤ n) (hk : 0 < k) (ha : 0 < a) (hab : a < b)
    (hu : ShellSmooth a b u) :
    ∃ F : StrongDual ℂ (Window n b), ∀ (v : Point n → ℂ), Test k b v →
      ∀ f : Window n b, (∀ x, f x = v x.val) → F f = L a b u v := by
  let E := testSpace n k b
  have hrep (f : E) : ∃ v, Test k b v ∧ ∀ x, f.val x = v x.val := f.property
  choose h ht hp using hrep
  have heq (f : E) (v : Point n → ℂ) (hv : Test k b v) (he : ∀ x, f.val x = v x.val) :
      L a b u (h f) = L a b u v :=
    same_test hn hk ha hab hu (ht f) hv fun x hx =>
      (hp f ⟨x,hx⟩).symm.trans (he ⟨x,hx⟩)
  let M : E →ₗ[ℂ] ℂ := {
    toFun := fun f => L a b u (h f)
    map_add' := by
      intro f g
      rw [heq (f+g) (fun x => h f x + h g x) (fun x hx => (ht f x hx).add (ht g x hx))
        (fun x => congrArg₂ (· + ·) (hp f x) (hp g x))]
      exact L_plus ha hab hu (ht f) (ht g)
    map_smul' := by
      intro z f
      rw [heq (z • f) (fun x => z * h f x) (fun x hx => (ht f x hx).mul z)
        (fun x => congrArg (z * ·) (hp f x))]
      exact L_scale ha hab u ((ht f).shell_ok _) _
  }
  have hc : Continuous M := by
    apply Metric.continuous_iff.mpr
    intro f ε hε
    obtain ⟨δ,hδ,hδ'⟩ := L_local hn hk ha hab hu (isOpen_lt econt (continuous_const (y := b+1)))
      (fun _ hx => hx.2.trans_lt (lt_add_one _)) hε
    refine ⟨δ,hδ,?_⟩
    intro g hg
    rw [dist_eq_norm]
    apply hδ' (h g) (h f) (ht g) (ht f)
    intro x hx
    let y : region n (b+1) := ⟨x,show euclidean x ≤ b+1 from le_of_lt hx⟩
    have hl : dist (g.val y) (f.val y) < δ := (ContinuousMap.dist_apply_le_dist y).trans_lt hg
    rw [hp g,hp f,dist_eq_norm] at hl
    exact hl
  obtain ⟨F,hF,_⟩ := exists_extension_norm_eq E (⟨M,hc⟩ : StrongDual ℂ E)
  refine ⟨F,?_⟩
  intro v hv f he
  let w : E := ⟨f,v,hv,he⟩
  exact (hF w).trans (heq w v hv he)
end Size
end Passive
end
