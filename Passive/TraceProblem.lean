import Passive.JumpLimit

/-! Arbitrary continuous data on the finite array, including its full range of radii. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Boundary
open Physical Physical.Layer
variable {n : ℕ} {k : ℝ}

variable (A : Rig n)

/-- All continuous traces, without excluding the Dirichlet eigenfrequencies of a ball. -/
theorem trace_surjective (hn : 2 ≤ n) (hk : 0 < k) :
    traces A k = ⊤ := by
  let R := RadialKernel.build hn hk
  refine resolve (traces A k) ?_ ?_ (edgeMap_paired R A hn hk) (edgeMap_mem R A hn hk) ?_
  · intro x y z
    simp only [listPair, Pi.add_apply, dual_add, Finset.sum_add_distrib]
  · intro x y z
    simp only [listPair, Pi.add_apply, dual_add_right, Finset.sum_add_distrib]
  · intro g h x
    simp [listPair,dual,density_zero R A hn hk g h]

theorem solve_data (hn : 2 ≤ n) (hk : 0 < k) (f : A.Input) :
    ∃ U : Beam A k, U.edge = f := by
  change f ∈ traces A k
  rw [trace_surjective A hn hk]
  exact Submodule.mem_top

theorem trace_unique (hn : 2 ≤ n) (hk : 0 < k) (U V : Beam A k)
    (h : U.edge = V.edge) : EqOn U.f V.f A.zone := by
  have ht (i : A.J) (v : Sph n) := (U.trace i v).sub (V.trace i v)
  have hf : ∀ x ∈ A.zone, U.f x + (-1) * V.f x = 0 := by
    apply vanish_at hn hk (u := fun y => U.f y + (-1) * V.f y)
    · exact fun x hx => (U.smooth _ hx).add ((V.smooth _ hx).mul (-1))
    · exact U.out.add ⟨V.out.smooth.mono (fun _ h' => h'.mul (-1)),
        Emits.mul (x := id) (F := fun _ => V.f) V.out.limit V.out.smooth (-1)⟩
    · intro i v
      simpa [h,sub_eq_add_neg] using ht i v
  exact fun x hx => sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hf x hx)
end Boundary
end Passive
end
