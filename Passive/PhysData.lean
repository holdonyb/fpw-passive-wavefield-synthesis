import Passive.Runge

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
variable {n : ℕ} {k : ℝ}

/-- The exponent of spherical spreading. -/
def spread (n : ℕ) : ℝ := ((n : ℝ) - 1) / 2
def cis (k r : ℝ) : ℂ := Complex.exp (I * (k : ℂ) * r)
def outgoingScale (n : ℕ) (k r : ℝ) : ℂ :=
  ((r ^ spread n : ℝ) : ℂ) * cis (-k) r

/-- Normalization fixes the leading derivative at zero, also in dimension two. -/
structure Radial (n : ℕ) (k : ℝ) where
  f : ℝ → ℂ
  c : ℂ
  c_ne : c ≠ 0
  smooth : ContDiffOn ℝ ∞ f (Ioi 0)
  ode : ∀ r : ℝ, 0 < r →
    deriv (deriv f) r + (((n : ℂ) - 1) / r) * deriv f r + (k : ℂ)^2 * f r = 0
  nearD : Tendsto (fun r : ℝ => (r : ℂ)^(n-1) * deriv f r) (𝓝[>] 0) (𝓝 (-1))
  nearHigh : 3 ≤ n → Tendsto
    (fun r : ℝ => ((n : ℂ) - 2) * (r : ℂ)^(n-2) * f r) (𝓝[>] 0) (𝓝 1)
  nearTwo : n = 2 → Tendsto (fun r : ℝ => f r / (-(Real.log r : ℂ))) (𝓝[>] 0) (𝓝 1)
  far : Tendsto (fun r : ℝ => outgoingScale n k r * f r) atTop (𝓝 c)
  farD : Tendsto (fun r : ℝ => outgoingScale n k r * deriv f r) atTop (𝓝 (I*k*c))

abbrev Sph (n : ℕ) := {x : Point n // dot x x = 1}

def poisson (x : Point n) (u : Sph n) : ℝ :=
  (dot x x - 1) / euclidean (x - u.val)^n

def traceKernel (A B : ℝ → ℂ) (x : Point n) (u : Sph n) : ℂ :=
  (poisson x u : ℂ) * A (euclidean (x-u.val)) +
    B (euclidean (x-u.val)) / (euclidean (x-u.val) : ℂ)^(n-2)

def traceError (μ : Measure (Sph n)) (B : ℝ → ℂ) (φ : Sph n → ℂ) (v : Sph n) : ℂ :=
  ∫ u, B (euclidean (v.val-u.val)) / (euclidean (v.val-u.val) : ℂ)^(n-2) * φ u ∂μ

/-- The exterior Poisson jump and a weakly singular remainder. -/
structure SphereData (n : ℕ) where
  μ : Measure (Sph n)
  prob : IsProbabilityMeasure μ
  trace : ∀ (A B : ℝ → ℂ) (φ : Sph n → ℂ), ContinuousOn A (Ici 0) →
    ContinuousOn B (Ici 0) → B 0 = 0 → Continuous φ → ∀ v : Sph n,
    Tendsto (fun x => ∫ u, traceKernel A B x u * φ u ∂μ)
      (𝓝[{x : Point n | 1 < euclidean x}] v.val)
      (𝓝 (A 0 * φ v + traceError μ B φ v))
  error_cont : ∀ (B : ℝ → ℂ) (φ : Sph n → ℂ), ContinuousOn B (Ici 0) →
    B 0 = 0 → Continuous φ → Continuous (traceError μ B φ)
  error_bound : ∀ (B : ℝ → ℂ) (φ : Sph n → ℂ), ContinuousOn B (Ici 0) →
    B 0 = 0 → Continuous φ → ∀ C M : ℝ, 0 ≤ C → 0 ≤ M →
    (∀ r ∈ Icc (0:ℝ) 2, ‖B r‖ ≤ C) → (∀ u, ‖φ u‖ ≤ M) →
    ∀ v, ‖traceError μ B φ v‖ ≤ C*M

def ray (y : Point n) : Point n := (euclidean y)⁻¹ • y

def focus (k : ℝ) (d : Point n) (R : ℝ) (y x : Point n) : ℂ :=
  (((R/euclidean y)^spread n : ℝ) : ℂ) * cis k (euclidean y) *
    planeWave k d y * planeWave k (-ray y) x

structure Cloud (n : ℕ) where
  N : ℕ
  center : Fin N → Point n
  R : ℝ
  N_pos : 0 < N
  R_pos : 0 < R

def Cloud.mean (P : Cloud n) (k : ℝ) (d x : Point n) : ℂ :=
  (∑ i, focus k d P.R (P.center i) x) / P.N

def Cloud.sparse (P : Cloud n) (C B δ : ℝ) : Prop :=
  B < P.R ∧ P.R ^ spread n / P.N < δ ∧
  (∀ i, P.R / 2 ≤ euclidean (P.center i) ∧ euclidean (P.center i) ≤ 2*P.R) ∧
  (∀ i j, i ≠ j → B < euclidean (P.center i - P.center j)) ∧
  ∀ i, (∑ j, if i = j then (0:ℝ) else
    (P.R / euclidean (P.center i - P.center j)) ^ spread n) ≤ C * P.N

/-- A profile approximates one prescribed wave and is small far away.
Each requested phase can be implemented with arbitrary spacing and dilution. -/
structure Profile (k : ℝ) (d a : Point n) (K : Set (Point n)) (ε : ℝ) where
  H : Point n → ℂ
  C : ℝ
  C_pos : 0 < C
  close : ∀ x ∈ K, ‖H x - planeWave k a x‖ < ε
  decay : ∀ η : ℝ, 0 < η → ∃ B : ℝ, ∀ x, B ≤ euclidean x → ‖H x‖ < η
  sample : ∀ (z : ℂ), ‖z‖ = 1 → ∀ (B δ : ℝ), 0 < B → 0 < δ →
    ∃ P : Cloud n, P.sparse C B δ ∧ ∀ x, euclidean x ≤ B → ‖P.mean k d x - z * H x‖ < δ

end Physical
end Passive
end
