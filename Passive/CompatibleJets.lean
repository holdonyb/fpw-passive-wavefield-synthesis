import Passive.MovingOrigin

/-! Finite jets of germs with the true linear constraints, including dependencies between mixed derivatives. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Move
open Physical Physical.Layer
open Cavity
variable {n : ℕ} {k : ℝ}

variable {u v : Point n → ℂ} {x : Point n} {K : Set (Point n)}
  {S : Finset (Point n)} {m j : ℕ} {ε : ℝ}

abbrev Observations (S : Finset (Point n)) (m : ℕ) :=
  (↥S × (Σ i : Fin (m+1), Fin i.val → Fin n)) → ℂ

def sample (S : Finset (Point n)) (m : ℕ) (u : Point n → ℂ) :
    Observations S m := fun p =>
  iteratedDirectionalDerivative (List.ofFn p.2.2) u p.1.val

lemma sample_at (he : sample S m u = sample S m v)
    (hx : x ∈ S) (l : List (Fin n)) (hl : l.length ≤ m) :
    iteratedDirectionalDerivative l u x = iteratedDirectionalDerivative l v x := by
  let i : Fin (m+1) := ⟨l.length,Nat.lt_succ_of_le hl⟩
  have h := congrFun he (⟨x,hx⟩,⟨i,l.get⟩)
  change iteratedDirectionalDerivative (List.ofFn l.get) u x =
    iteratedDirectionalDerivative (List.ofFn l.get) v x at h
  rwa [List.ofFn_get] at h

lemma sample_le (hS : (S:Set (Point n)) ⊆ K)
    (h : CmError K (⟨u⟩ : JetField n m) ⟨v⟩ ε) :
    ‖sample S m u - sample S m v‖ ≤ ε := by
  apply (pi_norm_le_iff_of_nonneg h.1.le).mpr
  rintro ⟨x,i,l⟩
  have hm : (List.ofFn l).length ≤ m := (List.length_ofFn.trans_le
    (Nat.le_of_lt_succ i.isLt))
  exact (h.2 ⟨List.ofFn l,hm⟩ x (hS x.property)).le

lemma iter_reg (hu : ∀ᶠ y in 𝓝 x, Regular k u y) (l : List (Fin n)) :
    Regular k (iteratedDirectionalDerivative l u) x := by
  induction l generalizing x with
  | nil => exact hu.self_of_nhds
  | cons i l ih =>
    exact Regular.d (hu.eventually_nhds.mono fun _ hy => ih hy) (Pi.single i 1)

lemma iter_add (hu : ∀ᶠ y in 𝓝 x, Regular k u y)
    (hv : ∀ᶠ y in 𝓝 x, Regular k v y) (l : List (Fin n)) :
    iteratedDirectionalDerivative l (fun z => u z + v z) x =
      iteratedDirectionalDerivative l u x + iteratedDirectionalDerivative l v x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have h : iteratedDirectionalDerivative l (fun z => u z+v z) =ᶠ[𝓝 x]
        fun z => iteratedDirectionalDerivative l u z + iteratedDirectionalDerivative l v z := by
      filter_upwards [hu.eventually_nhds,hv.eventually_nhds] with y hy hy' using ih hy hy'
    exact (dcongr h (Pi.single i 1)).eq_of_nhds.trans
      (dplus (dif (iter_reg hu l).smooth) (dif (iter_reg hv l).smooth) _)

lemma iter_mul (hu : ∀ᶠ y in 𝓝 x, Regular k u y)
    (c : ℂ) (l : List (Fin n)) :
    iteratedDirectionalDerivative l (fun z => c * u z) x =
      c * iteratedDirectionalDerivative l u x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have h : iteratedDirectionalDerivative l (fun z => c * u z) =ᶠ[𝓝 x]
        fun z => c * iteratedDirectionalDerivative l u z := by
      filter_upwards [hu.eventually_nhds] with y hy using ih hy
    exact (dcongr h (Pi.single i 1)).eq_of_nhds.trans
      (dmul c (dif (iter_reg hu l).smooth) _)

def Germ (k : ℝ) (K : Set (Point n)) (u : Point n → ℂ) :=
  ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ x ∈ U, Regular k u x

lemma Germ.at_point (h : Germ k K u) (hx : x ∈ K) :
    ∀ᶠ y in 𝓝 x, Regular k u y := by
  obtain ⟨U,ho,hs,hu⟩ := h
  exact (ho.eventually_mem (hs hx)).mono hu

lemma Germ.add (h : Germ k K u) (g : Germ k K v) : Germ k K (fun x => u x + v x) := by
  obtain ⟨U,ho,hs,hu⟩ := h
  obtain ⟨V,hp,ht,hv⟩ := g
  exact ⟨U ∩ V,ho.inter hp,subset_inter hs ht,fun z hz => (hu z hz.1).add (hv z hz.2)⟩

lemma Germ.mul (h : Germ k K u) (c : ℂ) : Germ k K (fun x => c * u x) := by
  obtain ⟨U,ho,hs,hu⟩ := h
  exact ⟨U,ho,hs,fun z hz => (hu z hz).mul c⟩

lemma germ_zero (k : ℝ) (K : Set (Point n)) : Germ k K (fun _ => 0) :=
  ⟨univ,isOpen_univ,subset_univ _,fun _ _ => zeroReg⟩

lemma sample_add (hS : (S:Set (Point n)) ⊆ K) (hu : Germ k K u) (hv : Germ k K v) :
    sample S m (fun x => u x+v x) = sample S m u + sample S m v := by
  funext p
  exact iter_add (hu.at_point (hS p.1.property)) (hv.at_point (hS p.1.property)) _

lemma sample_mul (hS : (S:Set (Point n)) ⊆ K) (hu : Germ k K u) (c : ℝ) :
    sample S m (fun x => (c:ℂ)*u x) = c • sample S m u := by
  funext p
  rw [Pi.smul_apply,Complex.real_smul]
  exact iter_mul (hu.at_point (hS p.1.property)) _ _

lemma sample_zero (S : Finset (Point n)) (m : ℕ) : sample S m (fun _ => 0) = 0 := by
  simpa using sample_mul (m := m) (subset_univ (S : Set (Point n))) (germ_zero 1 univ) 0

/-- Compatibility is exactly the image of the local solution space.
Every linear combination uses the intersection of the open neighborhoods. -/
def space (k : ℝ) (K : Set (Point n)) (S : Finset (Point n)) (m : ℕ)
    (hS : (S : Set (Point n)) ⊆ K) : Submodule ℝ (Observations S m) where
  carrier := {a | ∃ f, Germ k K f ∧ sample S m f = a}
  zero_mem' := ⟨_,germ_zero k K,sample_zero S m⟩
  add_mem' := by
    rintro a b ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨_,hu.add hv,sample_add hS hu hv⟩
  smul_mem' := by
    rintro c a ⟨u,hu,rfl⟩
    exact ⟨_,hu.mul (c:ℂ),sample_mul hS hu c⟩
end Move
end Passive
end
