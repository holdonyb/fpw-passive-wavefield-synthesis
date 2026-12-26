import Passive.PhysDrive

/-! Finite arrays, exterior traces and uniform response estimates. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}

/-- An index is kept throughout the boundary solves. The final configuration
lists each of the indices exactly once. -/
structure Rig (n : ℕ) where
  J : Type
  inst : Fintype J
  b : J → Ball n
  apart : ∀ i j, i ≠ j →
    (b i).radius + (b j).radius < euclidean ((b i).center - (b j).center)

attribute [instance] Rig.inst

namespace Rig

variable (A : Rig n)

abbrev Input := A.J → Density n

def input (k : ℝ) (d : Point n) : A.Input := fun i => drive k d (A.b i)

theorem inputNorm (k : ℝ) (d : Point n) : ‖A.input k d‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => driveNorm _ _ _

theorem valNorm (v : A.Input) (i : A.J) (u : Sph n) : ‖v i u‖ ≤ ‖v‖ :=
  ((v i).norm_coe_le_norm u).trans (norm_le_pi_norm v i)

theorem inputBound {v : A.Input} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i u, ‖v i u‖ ≤ C) : ‖v‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg hC).mpr fun i => (ContinuousMap.norm_le _ hC).mpr (h i)

def zone := {x | ∀ i, x ∈ outside (A.b i)}
def Remote (B : ℝ) := ∀ i, B + (A.b i).radius < euclidean (A.b i).center
def Enclosed (B : ℝ) := ∀ i, euclidean (A.b i).center + (A.b i).radius ≤ B

theorem zoneOpen : IsOpen A.zone := by
  have h : A.zone = ⋂ i, outside (A.b i) := by ext; simp [zone]
  rw [h]
  exact isOpen_iInter_of_finite fun _ => openOutside _

theorem controls {B : ℝ} (h : A.Remote B) : region n B ⊆ A.zone := by
  intro x hx i
  have hx' : euclidean x ≤ B := hx
  change (A.b i).radius < euclidean (x - (A.b i).center)
  rw [ecomm]
  exact lt_of_lt_of_le (by linarith [h i]) (elower _ _)

theorem outsideRim {i j : A.J} (hij : i ≠ j) (u : Sph n) :
    rim (A.b i) u.val ∈ outside (A.b j) := by
  have h := rimLower (A.b i) u (A.b j).center
  rw [ecomm _ (A.b i).center,ecomm _ (rim _ _)] at h
  exact lt_of_lt_of_le (by linarith [A.apart i j hij]) h

theorem enclosure : ∃ B : ℝ, 0 < B ∧ A.Enclosed B := by
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun i => euclidean (A.b i).center + (A.b i).radius)
  exact ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),
    fun i => (hC (mem_range_self i)).trans (le_max_right _ _)⟩

theorem eventuallyZone : ∀ᶠ x in infinityE n, x ∈ A.zone := by
  obtain ⟨B,_,hb⟩ := A.enclosure
  filter_upwards [goFar.eventually (eventually_gt_atTop B)] with x hx i
  exact lt_of_lt_of_le (by linarith [hb i]) (elower x (A.b i).center)

theorem disjoint {i j : A.J} (hij : i ≠ j) : (A.b i).disjoint (A.b j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hx' : euclidean (x - (A.b i).center) ≤ (A.b i).radius := hx
  have hy' : euclidean (x - (A.b j).center) ≤ (A.b j).radius := hy
  rw [ecomm] at hx'
  exact (A.apart i j hij).not_ge ((etris _ x _).trans (add_le_add hx' hy'))

def config : Configuration n where
  balls := Finset.univ.toList.map A.b
  pairwise_disjoint := List.pairwise_map.mpr
    ((Finset.nodup_toList _).pairwise_of_forall_ne fun _ _ _ _ h => A.disjoint h)

theorem memConfig {b : Ball n} : b ∈ A.config.balls ↔ ∃ i, A.b i = b := by
  simp [config]

theorem exteriorConfig : exterior A.config = A.zone := by
  ext x
  simp only [exterior,Configuration.carrier,mem_compl_iff,mem_iUnion,A.memConfig,
    Ball.carrier,mem_setOf_eq,zone,outside]
  constructor
  · intro h i
    exact lt_of_not_ge fun h' => h ⟨_,⟨i,rfl⟩,h'⟩
  · rintro h ⟨_,⟨i,rfl⟩,hi⟩
    exact (h i).not_ge hi

end Rig

/-- Scattered field and its continuous exterior trace. Interior values
are irrelevant, so the trace is specified via the exterior filter. -/
structure Beam (A : Rig n) (k : ℝ) where
  f : Point n → ℂ
  edge : A.Input
  smooth : ∀ x ∈ A.zone, Regular k f x
  trace : ∀ (i : A.J) (u : Sph n),
    Tendsto f (𝓝[A.zone] (rim (A.b i) u.val)) (𝓝 (edge i u))
  out : Radiates k f

/-- A boundary response with uniform decay on differences of bounded data. -/
structure Driver (A : Rig n) (k : ℝ) where
  lift : A.Input → Beam A k
  zero : ∀ x ∈ A.zone, (lift 0).f x = 0
  zeroEdge : (lift 0).edge = 0
  tail : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, ∀ x, B ≤ euclidean x →
    ∀ v w, ‖(lift v).f x - (lift w).f x‖ ≤ δ * ‖v - w‖

namespace Driver

variable {A : Rig n} (L : Driver A k)

def Cost (B M : ℝ) : Prop :=
  ∀ x, euclidean x ≤ B → ∀ v w, ‖(L.lift v).f x - (L.lift w).f x‖ ≤ M * ‖v-w‖

def residual (v : A.Input) : A.Input := v - (L.lift v).edge

def Defect (δ : ℝ) : Prop :=
  ∀ v w, ‖L.residual v - L.residual w‖ ≤ δ * ‖v-w‖

def Exact : Prop := ∀ v, (L.lift v).edge = v

def Realizes (d : Point n) (H : Point n → ℂ) (B e : ℝ) : Prop :=
  ∀ x, euclidean x ≤ B → ‖(L.lift (A.input k d)).f x - H x‖ ≤ e

theorem resZero : L.residual 0 = 0 := by rw [residual,L.zeroEdge,sub_zero]

theorem costBound {B M : ℝ} (hB : A.Remote B) (h : L.Cost B M)
    {x : Point n} (hx : euclidean x ≤ B) (v : A.Input) :
    ‖(L.lift v).f x‖ ≤ M * ‖v‖ := by
  have t := h x hx v 0
  rwa [L.zero x (A.controls hB hx),sub_zero,sub_zero] at t

end Driver

end Layer
end Physical
end Passive
end
