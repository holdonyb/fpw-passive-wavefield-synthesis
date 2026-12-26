import Passive.PhysAssemble
import Passive.Radial
import Passive.Sphere
import Passive.Profile
import Passive.Optics
import Passive.WeakRaw
import Passive.Finish

/-!
# Passive synthesis with fixed incident wave

The proof constructs a response to each finite packet by successively
placing weak arrays outside the preceding ones. The traces are solved
exactly for each finite array. Only the target approximation is a limit.
-/

noncomputable section
namespace Passive
namespace Physical

open Layer

theorem realize_values {n : ℕ} (hn : 2 ≤ n)
    (k : ℝ) (hk : 0 < k) (d : Point n) (hd : dot d d = 1)
    (P : WavePacket n) (B e : ℝ) (hB : 0 < B) (he : 0 < e) :
    ∃ (A : Rig n) (L : Driver A k), A.Remote B ∧ L.Exact ∧
      L.Realizes d (fun x => ∑ j, P.amplitude j * planeWave k (P.direction j) x) B e := by
  obtain ⟨R⟩ := exists_radial hn hk
  obtain ⟨S⟩ := exists_sphere hn
  have est : Estimates R S d :=
    ⟨optics_bound hn hk R S, fun {window tol} hWindow hTol =>
      optics_focus (B := window) (η := tol) hn hk R S hd hWindow hTol⟩
  refine assemble ?_ ?_ P B e hB he
  · intro a K ε ha hK hε
    exact exists_profile hn hk hd ha hK hε
  · intro a K ε U β hβ
    exact weak_raw hn hk R S hd est U hβ

/-- Construct the actual scattering input, independently of local synthesis. -/
def realization {n : ℕ} (hn : 2 ≤ n) (m : ℕ) : PassiveRealization n m :=
  Classical.choice (finish_realization hn m (realize_values hn))

end Physical

/-- All allowed compact targets, arbitrary finite order, any positive clearance. -/
theorem local_synthesis {n : ℕ} (hn : 2 ≤ n) (m : ℕ) : LocalSynthesis n m :=
  synthesis_from_analytic_interfaces hn (Runge.herglotz hn m) (Physical.realization hn m)

/-- Audit the two separate constructions as well as the final theorem. -/
theorem analytic_inputs_and_synthesis (n m : ℕ) (hn : 2 ≤ n) :
    Nonempty (HerglotzApproximation n m) ∧ Nonempty (PassiveRealization n m) ∧
      LocalSynthesis n m :=
  ⟨⟨Runge.herglotz hn m⟩,⟨Physical.realization hn m⟩,local_synthesis hn m⟩

end Passive
end
