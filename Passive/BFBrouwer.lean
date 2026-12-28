import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed points on closed balls

The grid argument uses mod-two cubical cochains. A cell is given by its free
coordinates and its lowest vertex. Taking the coboundary sums the two faces in
each free coordinate. A recursively defined cochain has total value one on
the grid, but vanishes on any cell where one of its required colors is constant.
-/

namespace Passive.Brouwer

open Finset

private abbrev Bit := ZMod 2
private abbrev Pt (ι : Type) := ι → ℕ
private abbrev Cochain (ι : Type) := Finset ι → Pt ι → Bit

section Combinatorics

variable {ι : Type} [DecidableEq ι]

private def move (i : ι) (n : ℕ) (v : Pt ι) : Pt ι :=
  fun j => if j = i then v j + n else v j

private lemma move_zero (i : ι) (v : Pt ι) : move i 0 v = v := by
  ext j
  simp [move]

private lemma move_add (i : ι) (a b : ℕ) (v : Pt ι) :
    move i a (move i b v) = move i (b + a) v := by
  ext j
  by_cases h : j = i <;> simp [move, h, add_assoc]

private lemma move_comm (i j : ι) (a b : ℕ) (v : Pt ι) :
    move i a (move j b v) = move j b (move i a v) := by
  ext k
  simp only [move]
  split <;> split <;> simp [add_right_comm]

private def cob (u : Cochain ι) : Cochain ι :=
  fun s v => ∑ i ∈ s, (u (s.erase i) (move i 1 v) + u (s.erase i) v)

/-- Each codimension-two face occurs in both orders of deletion. -/
private lemma cob_cob (u : Cochain ι) (s : Finset ι) (v : Pt ι) :
    cob (cob u) s v = 0 := by
  simp only [cob, ← sum_add_distrib]
  rw [sum_sigma' (σ := fun _ => ι)]
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ _
    dsimp only
    rw [erase_right_comm (a := i) (b := j), move_comm j i]
    rw [add_add_add_comm _ (u _ (move i 1 v))]
    apply CharTwo.add_self_eq_zero
  · rintro ⟨i, j⟩ hp _ heq
    exact (mem_erase.mp (mem_sigma.mp hp).2).1 (congrArg Sigma.fst heq)
  · rintro ⟨i, j⟩ hp
    obtain ⟨hi, hj⟩ := mem_sigma.mp hp
    obtain ⟨hji, hj⟩ := mem_erase.mp hj
    exact mem_sigma.mpr ⟨hj, mem_erase.mpr ⟨Ne.symm hji, hi⟩⟩
  · intro p _
    rfl

private def vertex (s : Finset ι) (v w : Pt ι) : Prop :=
  ∀ i, w i = v i ∨ (i ∈ s ∧ w i = v i + 1)

omit [DecidableEq ι] in
private lemma vertex_self (s : Finset ι) (v : Pt ι) : vertex s v v :=
  fun _ => Or.inl rfl

private lemma vertex_lower {s : Finset ι} {i : ι} {v w : Pt ι}
    (h : vertex (s.erase i) v w) : vertex s v w := by
  intro j
  exact (h j).imp_right fun t => ⟨(mem_erase.mp t.1).2, t.2⟩

private lemma vertex_upper {s : Finset ι} {i : ι} {v w : Pt ι}
    (hi : i ∈ s) (h : vertex (s.erase i) (move i 1 v) w) : vertex s v w := by
  intro j
  rcases h j with he | ⟨hmem, he⟩
  · by_cases hji : j = i
    · subst j
      exact Or.inr ⟨hi, by simpa [move] using he⟩
    · exact Or.inl (by simpa [move, hji] using he)
  · obtain ⟨hne, hj⟩ := mem_erase.mp hmem
    exact Or.inr ⟨hj, by simpa [move, hne] using he⟩

variable (c : ι → Pt ι → Bit)

/-- Form the next closed cochain by multiplying by a color at the lowest vertex
and applying the coboundary. -/
private def volume : List ι → Cochain ι
  | [] => fun _ _ => 1
  | i :: l => cob fun s v => c i v * volume l s v

private lemma cob_volume (l : List ι) (s : Finset ι) (v : Pt ι) :
    cob (volume c l) s v = 0 := by
  cases l with
  | nil => simp [cob, volume, CharTwo.add_self_eq_zero]
  | cons i l => rw [volume, cob_cob]

private lemma volume_zero {l : List ι} {i : ι} (hi : i ∈ l) (s : Finset ι) (v : Pt ι)
    (a : Bit) (h : ∀ w, vertex s v w → c i w = a) : volume c l s v = 0 := by
  induction l generalizing s v with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · calc
        _ = a * cob (volume c l) s v := by
          rw [volume, cob, cob, mul_sum]
          refine sum_congr rfl fun k hk => ?_
          rw [h _ (vertex_upper hk (vertex_self _ _)), h _ (vertex_self _ _), mul_add]
        _ = 0 := by rw [cob_volume, mul_zero]
    · rw [volume, cob]
      refine sum_eq_zero fun k hk => ?_
      rw [ih hi _ _ (fun w hw => h w (vertex_upper hk hw)),
        ih hi _ _ (fun w hw => h w (vertex_lower hw))]
      simp

variable (N : ℕ)

private def gridAux (f : Pt ι → Bit) : List ι → Pt ι → Bit
  | [], v => f v
  | i :: l, v => ∑ n ∈ range N, gridAux f l (move i n v)

private lemma grid_perm (f : Pt ι → Bit) {l t : List ι}
    (h : l.Perm t) (v : Pt ι) : gridAux N f l v = gridAux N f t v := by
  induction h generalizing v with
  | nil => rfl
  | cons _ _ ih =>
    rw [gridAux, gridAux]
    exact sum_congr rfl (fun _ _ => ih _)
  | swap i j l =>
    simp only [gridAux]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [move_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ v).trans (ih₂ v)

/-- Sum over the origins of the cells on a grid in the specified directions. -/
private noncomputable def grid (s : Finset ι) (f : Pt ι → Bit) : Pt ι → Bit :=
  gridAux N f s.toList

private lemma grid_empty (f : Pt ι → Bit) (v : Pt ι) : grid N ∅ f v = f v := by
  simp [grid, gridAux]

private lemma grid_insert {s : Finset ι} {i : ι} (hi : i ∉ s)
    (f : Pt ι → Bit) (v : Pt ι) :
    grid N (insert i s) f v = ∑ n ∈ range N, grid N s f (move i n v) := by
  rw [grid, grid_perm N f (toList_insert hi), gridAux]
  rfl

private lemma grid_move (s : Finset ι) (f : Pt ι → Bit) (v : Pt ι) (i : ι) (a : ℕ) :
    grid N s (fun w => f (move i a w)) v = grid N s f (move i a v) := by
  induction s using Finset.induction_on generalizing v with
  | empty => rw [grid_empty, grid_empty]
  | @insert j t hj ih =>
    rw [grid_insert N hj, grid_insert N hj]
    refine sum_congr rfl fun b _ => ?_
    rw [ih, move_comm]

private lemma grid_add (s : Finset ι) (f g : Pt ι → Bit) (v : Pt ι) :
    grid N s (fun w => f w + g w) v = grid N s f v + grid N s g v := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp only [grid_empty]
  | @insert j t hj ih =>
    simp only [grid_insert N hj, ih, sum_add_distrib]

private lemma grid_sum (s t : Finset ι) (f : ι → Pt ι → Bit) (v : Pt ι) :
    grid N s (fun w => ∑ j ∈ t, f j w) v = ∑ j ∈ t, grid N s (f j) v := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp only [grid_empty]
  | @insert j q hj ih =>
    simp only [grid_insert N hj, ih]
    rw [sum_comm]

private lemma grid_zero (s : Finset ι) (v : Pt ι) :
    grid N s (fun _ => 0) v = 0 := by
  induction s using Finset.induction_on generalizing v with
  | empty => rw [grid_empty]
  | @insert i s hi ih => simp [grid_insert N hi, ih]

private lemma grid_congr (s : Finset ι) (f g : Pt ι → Bit) (v : Pt ι)
    (h : ∀ w, (∀ i ∉ s, w i = v i) → (∀ i ∈ s, w i < v i + N) → f w = g w) :
    grid N s f v = grid N s g v := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    rw [grid_empty, grid_empty]
    exact h _ (fun _ _ => rfl) (by simp)
  | @insert i s hi ih =>
    rw [grid_insert N hi, grid_insert N hi]
    refine sum_congr rfl fun k hk => ih _ ?_
    intro w he hb
    apply h w
    · intro j hj
      simp only [mem_insert, not_or] at hj
      rw [he j hj.2]
      simp [move, hj.1]
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [he _ hi]
        simpa [move] using Nat.add_lt_add_left (mem_range.mp hk) (v j)
      · have hji : j ≠ i := by
          intro heq
          exact hi (heq ▸ hj)
        simpa [move, hji] using hb j hj

/-- Discrete Stokes formula. Each row telescopes, leaving its two end faces. -/
private lemma grid_cob (s : Finset ι) (u : Cochain ι) (v : Pt ι) :
    grid N s (cob u s) v =
      ∑ i ∈ s, (grid N (s.erase i) (u (s.erase i)) (move i N v) +
        grid N (s.erase i) (u (s.erase i)) v) := by
  unfold cob
  rw [grid_sum N s s (fun i w => u (s.erase i) (move i 1 w) + u (s.erase i) w)]
  refine sum_congr rfl fun i hi => ?_
  have hrow := grid_insert N (notMem_erase i s)
    (fun w => u (s.erase i) (move i 1 w) + u (s.erase i) w) v
  rw [insert_erase hi] at hrow
  rw [hrow]
  simp only [grid_add, grid_move, move_add]
  simpa only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, move_zero] using
    sum_range_sub (fun k => grid N (s.erase i) (u (s.erase i)) (move i k v)) N

/-- Each color is zero on the lower face and one on the opposite face. -/
private def ends : Prop :=
  ∀ i v, (v i = 0 → c i v = 0) ∧ (v i = N → c i v = 1)

private lemma grid_volume (hc : ends c N) (l : List ι) (hl : l.Nodup) (v : Pt ι)
    (hv : ∀ i ∈ l, v i = 0) : grid N l.toFinset (volume c l l.toFinset) v = 1 := by
  induction l generalizing v with
  | nil => simp [grid_empty, volume]
  | cons i l ih =>
    have hi : i ∉ l.toFinset := by simpa using hl.notMem
    have hvi : v i = 0 := hv i (by simp)
    rw [List.toFinset_cons, volume, grid_cob,
      sum_eq_single_of_mem i (mem_insert_self i l.toFinset)]
    · rw [erase_insert hi]
      have top :
          grid N l.toFinset (fun w => c i w * volume c l l.toFinset w) (move i N v) =
            grid N l.toFinset (volume c l l.toFinset) (move i N v) := by
        refine grid_congr N _ _ _ _ fun w he _ => ?_
        rw [(hc i w).2 (by rw [he i hi]; simp [move, hvi]), one_mul]
      have bottom :
          grid N l.toFinset (fun w => c i w * volume c l l.toFinset w) v = 0 := by
        rw [← grid_zero N l.toFinset v]
        refine grid_congr N _ _ _ _ fun w he _ => ?_
        rw [(hc i w).1 ((he i hi).trans hvi), zero_mul]
      rw [top, bottom, add_zero]
      apply ih (List.nodup_cons.mp hl).2
      intro j hj
      have hji : j ≠ i := by
        intro hji
        exact hl.notMem (hji ▸ hj)
      simp [move, hji, hv j (List.mem_cons_of_mem i hj)]
    · intro j hj hji
      have hjl : j ∈ l := List.mem_toFinset.mp ((mem_insert.mp hj).resolve_left hji)
      have hvj : v j = 0 := hv j (List.mem_cons_of_mem i hjl)
      let s := (insert i l.toFinset).erase j
      have hjs : j ∉ s := notMem_erase _ _
      have vanish (x : Pt ι) (hx : x j = 0 ∨ x j = N) :
          grid N s (fun w => c i w * volume c l s w) x = 0 := by
        rw [← grid_zero N s x]
        refine grid_congr N _ _ _ _ fun w he _ => ?_
        rw [volume_zero c hjl s w (c j x) ?_, mul_zero]
        intro y hy
        have hyj : y j = x j :=
          ((hy j).resolve_right (fun t => hjs t.1)).trans (he j hjs)
        rcases hx with hx | hx
        · rw [(hc j y).1 (hyj.trans hx), (hc j x).1 hx]
        · rw [(hc j y).2 (hyj.trans hx), (hc j x).2 hx]
      exact add_eq_zero_iff_eq_neg.mpr (by
        rw [vanish (move j N v) (Or.inr (by simp [move, hvj])), vanish v (Or.inl hvj), neg_zero])

/-- A cell in which every coordinate color takes more than one value. -/
private lemma exists_cell [Fintype ι] (hc : ends c N) :
    ∃ v : Pt ι, (∀ i, v i < N) ∧
      ∀ i (a : Bit), ¬ ∀ w, vertex univ v w → c i w = a := by
  by_contra h
  let l := (univ : Finset ι).toList
  have total := grid_volume c N hc l (nodup_toList _) 0 (fun _ _ => rfl)
  have hl : l.toFinset = univ := toList_toFinset _
  rw [hl] at total
  have vanish :
      grid N univ (volume c l univ) 0 = grid N (univ : Finset ι) (fun _ => 0) 0 := by
    refine grid_congr N _ _ _ _ fun v _ hv => ?_
    by_contra hcell
    apply h
    refine ⟨v, fun i => by simpa using hv i (mem_univ _), ?_⟩
    intro i a ha
    exact hcell (volume_zero c (show i ∈ l by simp [l]) univ v a ha)
  rw [grid_zero, total] at vanish
  exact one_ne_zero vanish

end Combinatorics

section Cube

variable {ι : Type} [Fintype ι]

private lemma fine_cell (c : ι → (ι → ℝ) → Bit) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hc : ∀ i x, (x i = -R → c i x = 0) ∧ (x i = R → c i x = 1)) :
    ∃ x ∈ Metric.closedBall (0 : ι → ℝ) R,
      ∀ i (a : Bit), ¬ ∀ y ∈ Metric.ball x δ, c i y = a := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / δ)
  have hn : 0 < (N : ℝ) := lt_trans (by positivity) hN
  let t := 2 * R / N
  have ht : 0 < t := div_pos (by positivity) hn
  have htN : t * N = 2 * R := div_mul_cancel₀ _ hn.ne'
  have hsmall : t < δ := (div_lt_iff₀' hn).mpr ((div_lt_iff₀ hδ).mp hN)
  let z : Pt ι → ι → ℝ := fun v i => t * v i - R
  have hends : ends (fun i v => c i (z v)) N := by
    intro i v
    constructor
    · intro hi
      exact (hc i _).1 (by simp [z, hi])
    · intro hi
      apply (hc i _).2
      change t * v i - R = R
      rw [hi, htN]
      ring
  obtain ⟨v, hv, hcell⟩ := exists_cell _ _ hends
  refine ⟨z v, mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · apply (pi_norm_le_iff_of_nonneg hR.le).mpr
    intro i
    rw [Real.norm_eq_abs, abs_le]
    change -R ≤ t * v i - R ∧ t * v i - R ≤ R
    have hlow : 0 ≤ t * v i := by positivity
    have hhigh := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (hv i)) ht
    constructor <;> linarith
  · intro i a ha
    apply hcell i a
    intro w hw
    apply ha
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]
    intro j
    rw [Pi.sub_apply, Real.norm_eq_abs]
    rcases hw j with hj | ⟨_, hj⟩
    · simpa [z, hj] using hδ
    · have he : z w j - z v j = t := by
        simp only [z, hj, Nat.cast_add, Nat.cast_one]
        ring
      rwa [he, abs_of_pos ht]

/-- Without a fixed point, near each point some coordinate has a constant
strict sign of displacement. A Lebesgue number contradicts the grid lemma. -/
private lemma cube_fixed {R : ℝ} (hR : 0 < R) (f : (ι → ℝ) → ι → ℝ)
    (hf : Continuous f) (hb : ∀ x, ‖f x‖ < R) : ∃ x, f x = x := by
  by_contra h
  let c : ι → (ι → ℝ) → Bit := fun i x => if f x i ≤ x i then 1 else 0
  have hc : ∀ i x, (x i = -R → c i x = 0) ∧ (x i = R → c i x = 1) := by
    intro i x
    have hbound := (norm_le_pi_norm (f x) i).trans_lt (hb x)
    rw [Real.norm_eq_abs, abs_lt] at hbound
    constructor
    · intro he
      exact if_neg (not_le.mpr (he.trans_lt hbound.1))
    · intro he
      exact if_pos (hbound.2.le.trans he.symm.le)
  let U := {s : Set (ι → ℝ) | IsOpen s ∧ ∃ i a, ∀ y ∈ s, c i y = a}
  have hcover : Metric.closedBall (0 : ι → ℝ) R ⊆ ⋃₀ U := by
    intro x _
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show f x ≠ x from fun hx => h ⟨x, hx⟩)
    have hf' : Continuous (fun y => f y i) := (continuous_apply i).comp hf
    apply Set.mem_sUnion.mpr
    rcases lt_or_gt_of_ne hi with hi | hi
    · refine ⟨{y | f y i < y i}, ⟨isOpen_lt hf' (continuous_apply i), i, 1, ?_⟩, hi⟩
      intro y hy
      exact if_pos (show f y i < y i from hy).le
    · refine ⟨{y | y i < f y i}, ⟨isOpen_lt (continuous_apply i) hf', i, 0, ?_⟩, hi⟩
      intro y hy
      exact if_neg (not_le.mpr hy)
  obtain ⟨δ, hδ, hsub⟩ := lebesgue_number_lemma_of_metric_sUnion
    (isCompact_closedBall _ _) (fun _ hs => hs.1) hcover
  obtain ⟨x, hx, hv⟩ := fine_cell c hR hδ hc
  obtain ⟨s, ⟨_, i, a, ha⟩, hball⟩ := hsub x hx
  exact hv i a (fun y hy => ha y (hball hy))

end Cube

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}

private noncomputable def retract (hr : 0 < r) (x : E) :
    Metric.closedBall (0 : E) r :=
  ⟨(r / max r ‖x‖) • x, by
    have hp : 0 < max r ‖x‖ := hr.trans_le (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hp),
      div_mul_eq_mul_div, div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le⟩

private lemma continuous_retract (hr : 0 < r) : Continuous (retract (E := E) hr) := by
  have hd : Continuous (fun x : E => r / max r ‖x‖) :=
    continuous_const.div (continuous_const.max continuous_norm)
      (fun _ => (hr.trans_le (le_max_left _ _)).ne')
  exact (hd.smul continuous_id).subtype_mk _

private lemma retract_eq (hr : 0 < r) {x : E} (hx : ‖x‖ ≤ r) : (retract hr x).val = x := by
  simp [retract, max_eq_left hx, div_self hr.ne']

/-- Brouwer's fixed point theorem for a closed ball in a finite-dimensional
real normed space. The norm need not come from an inner product. -/
theorem fixed_point {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r) (f : Metric.closedBall (0 : E) r → E)
    (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ r) : ∃ x, f x = x.val := by
  let e := (Module.finBasis ℝ E).equivFunL
  let T := e.toContinuousLinearMap
  let g := fun x => e (f (retract hr (e.symm x)))
  have hg : Continuous g :=
    e.continuous.comp (hf.comp ((continuous_retract hr).comp e.symm.continuous))
  have hg_bound : ∀ x, ‖g x‖ < ‖T‖ * r + 1 := by
    intro x
    have hT := T.le_opNorm (f (retract hr (e.symm x)))
    exact lt_of_le_of_lt (hT.trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg T)))
      (lt_add_one _)
  obtain ⟨x, hx⟩ := cube_fixed (by positivity) g hg hg_bound
  let z := retract hr (e.symm x)
  have hz : f z = e.symm x := e.injective (by rw [e.apply_symm_apply]; exact hx)
  have hs : ‖e.symm x‖ ≤ r := by rw [← hz]; exact hb z
  exact ⟨z, hz.trans (retract_eq hr hs).symm⟩

end Passive.Brouwer
