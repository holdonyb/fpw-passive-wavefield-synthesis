import Passive.ProfileDecay

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}
namespace Beam
open Runge

/- Uniform positive rectangular cubature on a box. -/
abbrev Grid (n M : ℕ) := Fin n → Fin M
variable {M : ℕ} {Q : Block n} {y : Point n}

theorem grid_card (n M : ℕ) : Fintype.card (Grid n M) = M^n := by
  simp [Grid]

def Block.pitch (Q : Block n) (M : ℕ) : ℝ := Q.h/M
def Block.tag (Q : Block n) (i : Grid n M) : Point n :=
  fun j => Q.b j + ((i j).val : ℝ) * Q.pitch M
def Block.cell (Q : Block n) (i : Grid n M) : Set (Point n) :=
  tile (Q.tag i) (Q.pitch M)

theorem pitch_pos (Q : Block n) (hM : 0 < M) : 0 < Q.pitch M :=
  div_pos Q.hp (by exact_mod_cast hM)

theorem pitch_times (Q : Block n) (hM : 0 < M) : M * Q.pitch M = Q.h :=
  mul_div_cancel₀ Q.h (by exact_mod_cast hM.ne')

theorem cell_sub (Q : Block n) (hM : 0 < M) (i : Grid n M) : Q.cell i ⊆ Q.region := by
  intro y hy
  apply mem_tile.mpr
  intro j
  obtain ⟨ha,hb⟩ := mem_tile.mp hy j
  dsimp only [Block.tag] at ha hb
  have ht := pitch_pos Q hM
  have hl : ((i j).val : ℝ)+1 ≤ M := by exact_mod_cast (i j).isLt
  constructor
  · exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) ht.le)).trans ha
  · have he := mul_le_mul_of_nonneg_right hl ht.le
    rw [pitch_times Q hM] at he
    linarith

theorem tag_mem (Q : Block n) (hM : 0 < M) (i : Grid n M) : Q.tag i ∈ Q.full := by
  apply Q.sub
  apply cell_sub Q hM i
  exact mem_tile.mpr fun _ => ⟨le_rfl,lt_add_of_pos_right _ (pitch_pos Q hM)⟩

theorem cell_dist (hM : 0 < M) {i : Grid n M} (hy : y ∈ Q.cell i) :
    dist y (Q.tag i) ≤ Q.pitch M := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (pitch_pos Q hM).le).mpr
  intro j
  obtain ⟨ha,hb⟩ := mem_tile.mp hy j
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha)]
  linarith

theorem cell_floor (hM : 0 < M) (hy : y ∈ Q.region) (i : Grid n M) :
    y ∈ Q.cell i ↔ ∀ j, ⌊(y j - Q.b j)/Q.pitch M⌋₊ = (i j).val := by
  rw [Block.cell, mem_tile]
  apply forall_congr'
  intro j
  have ht := pitch_pos Q hM
  have ha := (mem_tile.mp hy j).1
  rw [Nat.floor_eq_iff (div_nonneg (sub_nonneg.mpr ha) ht.le),
    le_div_iff₀ ht, div_lt_iff₀ ht]
  dsimp only [Block.tag]
  constructor
  · rintro ⟨h,g⟩
    constructor <;> linarith
  · rintro ⟨h,g⟩
    constructor <;> linarith

theorem cell_union (Q : Block n) (hM : 0 < M) :
    ⋃ i : Grid n M, Q.cell i = Q.region := by
  apply Set.Subset.antisymm (Set.iUnion_subset_iff.mpr (cell_sub Q hM))
  intro y hy
  have h (j : Fin n) : ⌊(y j - Q.b j)/Q.pitch M⌋₊ < M := by
    obtain ⟨ha,hb⟩ := mem_tile.mp hy j
    have ht := pitch_pos Q hM
    rw [Nat.floor_lt (div_nonneg (sub_nonneg.mpr ha) ht.le),
      div_lt_iff₀ ht, pitch_times Q hM]
    linarith
  let i : Grid n M := fun j => ⟨_,h j⟩
  exact Set.mem_iUnion.mpr ⟨i, (cell_floor hM hy i).mpr (fun _ => rfl)⟩

theorem cells_disjoint (Q : Block n) (hM : 0 < M) :
    Pairwise (fun i j : Grid n M => Disjoint (Q.cell i) (Q.cell j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro y hi hj
  have hy := cell_sub Q hM i hi
  apply hij
  exact funext fun l => Fin.ext (((cell_floor hM hy i).mp hi l).symm.trans
    ((cell_floor hM hy j).mp hj l))

def subblock (Q : Block n) (hM : 0 < M) (i : Grid n M) : Block n :=
  ⟨Q.tag i, Q.pitch M, pitch_pos Q hM⟩

theorem subblock_sub (Q : Block n) (hM : 0 < M) (i : Grid n M) :
    (subblock Q hM i).full ⊆ Q.full := by
  intro y hy
  have hp := tag_mem Q hM i
  refine ⟨le_trans hp.1 hy.1,fun l => ?_⟩
  have hl : ((i l).val : ℝ)+1 ≤ M := by exact_mod_cast (i l).isLt
  have he := mul_le_mul_of_nonneg_right hl (pitch_pos Q hM).le
  rw [pitch_times Q hM] at he
  have hu : y l ≤ Q.b l + ((i l).val:ℝ) * Q.pitch M + Q.pitch M := hy.2 l
  dsimp
  linarith

theorem avg_cells {f : Point n → ℂ} (hM : 0 < M) (hf : ContinuousOn f Q.full) :
    (∑ i : Grid n M, (subblock Q hM i).avg f) / (M:ℂ)^n = Q.avg f := by
  have hi (i : Grid n M) : IntegrableOn f (Q.cell i) :=
    (hf.integrableOn_compact Q.compact).mono_set ((cell_sub Q hM i).trans Q.sub)
  have hu := integral_iUnion_fintype (s := fun i : Grid n M => Q.cell i)
    (fun _ => tile_meas _ _) (cells_disjoint Q hM) hi
  rw [cell_union Q hM] at hu
  change (∑ i : Grid n M, (∫ y in Q.cell i, f y) / (Q.pitch M:ℂ)^n) / (M:ℂ)^n =
    (∫ y in Q.region, f y) / (Q.h:ℂ)^n
  rw [← Finset.sum_div, div_div, ← mul_pow, ← hu, mul_comm (Q.pitch M:ℂ)]
  have h : (M:ℂ) * (Q.pitch M:ℂ) = (Q.h:ℂ) := by exact_mod_cast pitch_times Q hM
  rw [h]

theorem grid_compare {f : Point n → ℂ} {g : Grid n M → ℂ} {η : ℝ}
    (hM : 0 < M) (hf : ContinuousOn f Q.full)
    (h : ∀ i, ∀ y ∈ (subblock Q hM i).full, ‖f y - g i‖ ≤ η) :
    ‖(∑ i, g i) / (M:ℂ)^n - Q.avg f‖ ≤ η := by
  have hc (i : Grid n M) : ‖g i - (subblock Q hM i).avg f‖ ≤ η := by
    rw [norm_sub_rev]
    exact Block.avg_close _ (hf.mono (subblock_sub Q hM i)) (h i)
  rw [← avg_cells hM hf, ← sub_div, ← Finset.sum_sub_distrib, norm_div,
    norm_pow, Complex.norm_natCast]
  refine (div_le_iff₀ (pow_pos (by exact_mod_cast hM : 0 < (M : ℝ)) _)).mpr ?_
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => hc i)).trans
  simp [mul_comm]

end Beam
end Physical
end Passive
end
