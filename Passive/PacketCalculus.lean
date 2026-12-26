import Passive.JetIntegral

/-! Packet derivatives, the equation, convolution multipliers and the incident convention. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
namespace Passive
namespace Runge
variable {n : ℕ} {K : Set (Point n)} {k : ℝ}
open Complex (I)

variable {m : ℕ} {g : Point n → ℂ}

theorem packet_contDiff (A : WavePacket n) (k : ℝ) (m : ℕ) :
    ContDiff ℝ m (packet A k) := by
  unfold packet
  exact ContDiff.sum fun i _ => contDiff_const.mul (planeWave_contDiff_order m k (A.direction i))

def factor (k : ℝ) (d : Point n) : List (Fin n) → ℂ
  | [] => 1
  | i :: l => factor k d l * (I * k * d i)

theorem packet_jet (A : WavePacket n) (k : ℝ) (l : List (Fin n)) :
    iteratedDirectionalDerivative l (packet A k) = fun x =>
      ∑ i, (A.amplitude i * factor k (A.direction i) l) * planeWave k (A.direction i) x := by
  induction l with
  | nil => funext x; simp [packet, iteratedDirectionalDerivative, factor]
  | cons i l ih =>
    change directionalDerivative i (iteratedDirectionalDerivative l (packet A k)) = _
    rw [ih]
    funext x
    have hd (r : Fin A.count) : DifferentiableAt ℝ (planeWave k (A.direction r)) x :=
      (hasFDerivAt_planeWave _ _ _).differentiableAt
    unfold directionalDerivative
    rw [fderiv_fun_sum (A := fun r y => (A.amplitude r * factor k (A.direction r) l)
      * planeWave k (A.direction r) y) (fun r _ => (hd r).const_mul _),
      sum_apply]
    apply Finset.sum_congr rfl
    intro r _
    rw [fderiv_const_mul (hd r), smul_apply, smul_eq_mul]
    change _ * directionalDerivative i (planeWave _ _) _ = _
    rw [directionalDerivative_planeWave, factor]
    ring

theorem plane_sub (k : ℝ) (d x y : Point n) :
    planeWave k d (x-y) = planeWave k d x * planeWave (-k) d y := by
  have he : dot d (x-y) = dot d x - dot d y := by
    simp [dot,mul_sub, Finset.sum_sub_distrib]
  rw [planeWave, planeWave, planeWave, he, ← Complex.exp_add]
  push_cast
  congr 1
  ring

def averaged (A : WavePacket n) (k : ℝ) (g : Point n → ℂ) : WavePacket n :=
  { A with amplitude := fun i => A.amplitude i * ∫ y, g y * planeWave (-k) (A.direction i) y }

theorem averaged_packet (A : WavePacket n) (k : ℝ) (hg : Continuous g)
    (hc : HasCompactSupport g) (l : List (Fin n)) (x : Point n) :
    iteratedDirectionalDerivative l (packet (averaged A k g) k) x =
      conv g (iteratedDirectionalDerivative l (packet A k)) x := by
  rw [packet_jet, packet_jet]
  simp only [conv, averaged, Finset.mul_sum]
  have hi (i : Fin A.count) :
      Integrable (fun y => g y * (A.amplitude i * factor k (A.direction i) l *
        planeWave k (A.direction i) (x-y))) :=
    conv_integrable hg hc
      (continuous_const.mul (planeWave_contDiff k (A.direction i)).continuous) x
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul, ← integral_mul_const, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  rw [plane_sub]
  ring


theorem packet_pde (A : WavePacket n) (k : ℝ) (s : Set (Point n)) :
    HelmholtzEquation k (packet A k) s := by
  intro x _
  have h₂ (i : Fin n) : secondDirectionalDerivative i (packet A k) x =
      ∑ r, A.amplitude r * secondDirectionalDerivative i (planeWave k (A.direction r)) x := by
    change iteratedDirectionalDerivative [i,i] (packet A k) x = _
    rw [packet_jet]
    apply Finset.sum_congr rfl
    intro r _
    rw [secondDirectionalDerivative_planeWave, factor, factor, factor]
    ring
  unfold HelmholtzOperator laplacian
  simp_rw [h₂]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  change (∑ r, A.amplitude r * laplacian (planeWave k (A.direction r)) x) +
    (k : ℂ)^2 * packet A k x = 0
  simp_rw [laplacian_planeWave, A.unit, Complex.ofReal_one, mul_one]
  rw [packet, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun r _ => by ring

/-- The incident term can also be included in the homogeneous packet. -/
def prependIncident (A : WavePacket n) (d : Direction n) : WavePacket n where
  count := A.count+1
  amplitude := Fin.cons 1 A.amplitude
  direction := Fin.cons d.val A.direction
  unit := by
    intro i
    cases i using Fin.cases with
    | zero => simpa using d.property
    | succ i => simpa using A.unit i

theorem output_eq (A : WavePacket n) (k : ℝ) (d : Direction n) (m : ℕ) :
    (A.output k d.val m).value = packet (prependIncident A d) k := by
  funext x
  change _ = ∑ i : Fin (A.count+1),
    Fin.cons (α := fun _ : Fin (A.count+1) => ℂ) 1 A.amplitude i *
      planeWave k (Fin.cons (α := fun _ : Fin (A.count+1) => Point n) d.val A.direction i) x
  rw [Fin.sum_univ_succ]
  simp [WavePacket.output]

end Runge
end Passive
end
