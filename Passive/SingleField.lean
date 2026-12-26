import Passive.TraceSpace

/-! An algebraic obstruction generates a radiating potential vanishing in every ball. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

def away (b : Ball n) := {x : Point n | euclidean (x-b.center) ≠ b.radius}

lemma away_open (b : Ball n) : IsOpen (away b) :=
  isOpen_ne_fun (econt.comp (continuous_id.sub continuous_const)) continuous_const

lemma outer_away (b : Ball n) : outside b ⊆ away b := fun _ h => (ne_of_gt h)

lemma sep_pos {x : Point n} {b : Ball n} (hx : x ∈ away b) (u : Sph n) :
    0 < euclidean (x-rim b u.val) := by
  apply epos
  exact sub_ne_zero.mpr (fun h => hx (h.symm ▸ onrim b u))

variable (R : Radial n k) (S : SphereData n) (b : Ball n) (f : Density n)

def mono (p : Point n × Point n) := pole R (rim b p.2) p.1

lemma mono_family : Family (mono R b) (away b) := by
  intro x hx u
  let δ (t : Point n × Point n) := t.1 - rim b t.2
  have hd : ContDiff ℝ ∞ δ := by unfold δ rim; fun_prop
  have hp : 0 < euclidean (δ (x,u.val)) := sep_pos hx u
  exact (fsmooth R hp).comp (f := euclidean ∘ δ) (x,u.val)
    ((eSmooth hp).comp (f := δ) (x,u.val) hd.contDiffAt)

def single := avg S f (mono R b)

lemma single_reg {x : Point n} (h : x ∈ away b) :
    Regular k (single R S b f) x :=
  (mono_family R b).reg S f (away_open b) h fun u => pole_regular R (sep_pos h u)

lemma single_out : Radiates k (single R S b f) := by
  have hfar : ∀ᶠ y in infinityE n, y ∈ away b :=
    (farOutside b (x := id) goFar).mono (fun _ h => outer_away b h)
  refine ⟨hfar.mono (fun _ h => single_reg R S b f h),Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hp : 0 < ‖f‖+1 := by positivity
  let L := comap (fun p : Point n × Sph n => euclidean p.1) atTop
  have ht := emitsPole R (l := L) (x := Prod.fst)
    (z := fun p => rim b p.2.val) tendsto_comap (Eventually.of_forall fun p => rimBound b p.2)
  have hu : ∀ᶠ y in infinityE n, ∀ u : Sph n,
      dist (rad k (pole R (rim b u.val)) y) 0 < ε/(‖f‖+1) :=
    farUniform (Metric.tendsto_nhds.mp ht _ (div_pos hε hp))
  filter_upwards [hfar,hu] with y hy h
  rw [dist_zero_right,single,(mono_family R b).avgRad S f (away_open b) hy]
  apply lt_of_le_of_lt (b := ‖f‖ * (ε/(‖f‖+1)))
  · apply probNorm
    intro u
    rw [norm_mul]
    apply mul_le_mul (f.norm_coe_le_norm u) _ (norm_nonneg _) (norm_nonneg _)
    simpa [mono] using (h u).le
  · exact (mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hp)).trans_eq
      (mul_div_cancel₀ _ hp.ne')

lemma single_D {x : Point n} (hx : x ∈ away b) (v : Point n) :
    D v (single R S b f) x =
      ∫ u : Sph n, f u * D v (pole R (rim b u.val)) x ∂S.μ := by
  rw [single,(mono_family R b).avgD S f (away_open b) hx]
  apply integral_congr_ae
  filter_upwards with u
  simp only [smul_eq_mul,← (mono_family R b).dir_eq hx u]
  rfl

lemma single_D_int {x : Point n} (hx : x ∈ away b) (v : Point n) :
    Integrable (fun u : Sph n => f u * D v (pole R (rim b u.val)) x) S.μ := by
  have h := cInt S (f.continuous.mul (((mono_family R b).dir v).cont hx))
  simp only [← (mono_family R b).dir_eq hx] at h
  exact h

lemma single_int {x : Point n} (hx : x ∈ away b) :
    Integrable (fun u : Sph n => f u * pole R (rim b u.val) x) S.μ :=
  cInt S (f.continuous.mul ((mono_family R b).cont hx))

variable (A : Rig n)

def field (g : A.Input) (x : Point n) : ℂ := ∑ i, single R S (A.b i) (g i) x

lemma field_reg (g : A.Input) {x : Point n} (hx : x ∈ A.zone) :
    Regular k (field R S A g) x :=
  Regular.sum _ (fun i _ => single_reg R S _ _ (outer_away _ (hx i)))

lemma field_out (g : A.Input) : Radiates k (field R S A g) :=
  Radiates.sum _ (fun _ _ => single_out R S _ _)

def inner (b : Ball n) := {x : Point n | euclidean (x - b.center) < b.radius}

lemma inner_open (b : Ball n) : IsOpen (inner b) :=
  isOpen_lt (econt.comp (continuous_id.sub continuous_const)) continuous_const

lemma inner_away {i : A.J} {y : Point n} (hy : y ∈ inner (A.b i)) (j : A.J) :
    y ∈ away (A.b j) := by
  by_cases h : i = j
  · subst j
    exact ne_of_lt hy
  · change euclidean (y-(A.b i).center) < (A.b i).radius at hy
    change euclidean (y-(A.b j).center) ≠ (A.b j).radius
    exact fun he => (Set.disjoint_left.mp (A.disjoint h)) (a := y) hy.le he.le

lemma interior_pole {i : A.J} {y : Point n} (hy : y ∈ inner (A.b i)) :
    ∃ q ∈ traces A k, ∀ j u, q j u = pole R y (rim (A.b j) u.val) := by
  have hp (j : A.J) (u : Sph n) : 0 < euclidean (rim (A.b j) u.val - y) := by
    rw [ecomm]
    exact sep_pos (inner_away A hy j) u
  let q : A.Input := fun j => ⟨fun u => pole R y (rim (A.b j) u.val),by
    refine continuous_iff_continuousAt.mpr (fun u => ?_)
    exact (pole_smooth R (hp j u)).continuousAt.comp
      (f := fun v : Sph n => rim (A.b j) v.val) (by unfold rim; fun_prop)⟩
  have hr (x : Point n) (hx : x ∈ A.zone) : Regular k (pole R y) x := by
    have ne : x ≠ y := by
      rintro rfl
      exact (lt_asymm (show euclidean (x - (A.b i).center) < (A.b i).radius from hy) (hx i))
    exact pole_regular R (epos (sub_ne_zero.mpr ne))
  refine ⟨q,⟨⟨pole R y,q,hr,fun j u =>
    (pole_smooth R (hp j u)).continuousAt.continuousWithinAt,?_⟩,rfl⟩,fun _ _ => rfl⟩
  exact ⟨A.eventuallyZone.mono hr,emitsPole R (x := id) (z := fun _ => y)
    goFar (Eventually.of_forall fun _ => le_rfl)⟩

lemma interior_zero {g : A.Input} (h : ∀ q ∈ traces A k, listPair (dual S) q g = 0)
    {i : A.J} {y : Point n} (hy : y ∈ inner (A.b i)) :
    field R S A g y = 0 := by
  obtain ⟨q,hq,he⟩ := interior_pole R A hy
  refine Eq.trans ?_ (h q hq)
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards with u
  simp only [smul_eq_mul,mono,he,pole,ecomm y (rim (A.b j) u.val),mul_comm]
end Boundary
end Passive
end
