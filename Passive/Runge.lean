import Passive.Density

/-! Consequences and precise logical strength of the remaining physical input. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
namespace Passive
namespace Runge
variable {n : ℕ} {K : Set (Point n)} {k : ℝ}
open Complex (I)

variable {m : ℕ}

/-- A finite packet itself gives a legal smooth target on the original carrier. -/
def packetTarget (T : HelmholtzTarget n m k) (A : WavePacket n) (d : Direction n) :
    HelmholtzTarget n m k :=
  { T with
    field := (A.output k d.val m).value
    field_smooth := by rw [output_eq]; exact (packet_contDiff _ _ 2).contDiffOn
    jet_smooth := by rw [output_eq]; exact (packet_contDiff _ _ _).contDiffOn
    helmholtz := by rw [output_eq]; exact packet_pde _ _ _ }

/-- This implication is for auditing logical strength. It is not used in
the construction of the Runge input. -/
def realization_of_synthesis (h : LocalSynthesis n m) : PassiveRealization n m where
  realize := fun k hk d hd T A η b₀ hη hb =>
    h.2 k hk d hd (packetTarget T A ⟨d,hd⟩) η b₀ hη hb

theorem synthesis_of_realization (hn : 2 ≤ n) (P : PassiveRealization n m) :
    LocalSynthesis n m := synthesis_from_analytic_interfaces hn (herglotz hn m) P

theorem synthesis_iff_realization (hn : 2 ≤ n) :
    LocalSynthesis n m ↔ Nonempty (PassiveRealization n m) :=
  ⟨fun h => ⟨realization_of_synthesis h⟩,fun ⟨P⟩ => synthesis_of_realization hn P⟩

end Runge
end Passive
end
