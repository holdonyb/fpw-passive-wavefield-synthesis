import JetNecessity
import JetInterpolation
import Passive.FirstSamples

/-! Necessary and sufficient conditions for prescribing every entry of a finite table. -/

noncomputable section
open Set Filter Metric
open scoped Topology BigOperators ContDiff

namespace Passive.Moment
open Physical Physical.Layer Cavity Move
variable {n : ℕ} {k : ℝ} {j : ℕ} {x : Point n}
  {d : Point n} {a : List (Fin n) → ℂ} {S : Finset (Point n)}

theorem packet_iff (hn : 2 ≤ n) (hk : 0 < k) (p : Point n) :
    (∃ A : WavePacket n, ∀ l : List (Fin n), l.length ≤ j →
      iteratedDirectionalDerivative l (Runge.packet A k) p = a l) ↔
    Compatible k j a := by
  refine ⟨?_,packet_of_compatible hn hk p⟩
  rintro ⟨A,hA⟩
  exact classical_conditions hn hk isOpen_univ (mem_univ p)
    (Runge.packet_contDiff A k 2).contDiffOn (Runge.packet_pde A k univ) hA

theorem physical_necessity {P : ExternalDirichletProblem n}
    (hn : 2 ≤ n) (V : ScatteringSolution P) (hx : x ∈ exterior P.configuration)
    (he : ∀ l : List (Fin n), l.length ≤ j → iteratedDirectionalDerivative l V.total x = a l) :
    Compatible P.k j a :=
  classical_conditions hn P.frequency_pos (exterior_open _) hx V.total_smooth
    V.total_helmholtz he

/-- Each point can have its own jet order. Check compatibility separately
at each point. There are no additional constraints coupling distinct points. -/
theorem exact_tables_iff (hn : 2 ≤ n) (hk : 0 < k) (hd : dot d d = 1)
    (S : Finset (Point n)) (J : Point n → ℕ) (A : Point n → List (Fin n) → ℂ) (q : ℕ) :
    ExactAt k d S q (fun v x => ∀ l : List (Fin n), l.length ≤ J x →
      iteratedDirectionalDerivative l v x = A x l) ↔
      ∀ x ∈ S, Compatible k (J x) (A x) := by
  classical
  constructor
  · intro h x hx
    obtain ⟨P,hk',_,hc,_,_,_,⟨V⟩,_,hv⟩ := h 1 one_pos 1 one_pos 0
    rw [← hk']
    exact physical_necessity hn V (clearance_in_exterior hc hx) ((hv V).2 x hx)
  intro hc
  have hav (x : Point n) : ∃ M : WavePacket n, x ∈ S →
      ∀ l : List (Fin n), l.length ≤ J x →
        iteratedDirectionalDerivative l (Runge.packet M k) x = A x l := by
    by_cases hx : x ∈ S
    · obtain ⟨M,hM⟩ := packet_of_compatible hn hk x (hc x hx)
      exact ⟨M,fun _ => hM⟩
    exact ⟨⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩,fun h => (hx h).elim⟩
  choose M hM using hav
  have hg (x : Point n) (_ : x ∈ S) : Germ k {x} (Runge.packet (M x) k) :=
    ⟨univ,isOpen_univ,subset_univ _,fun z hz =>
       classical_regular hn (RadialKernel.build hn hk) isOpen_univ
         (Runge.packet_contDiff (M x) k 2).contDiffOn (Runge.packet_pde (M x) k univ) hz⟩
  have hA := interpolate_germs hn hk hd hg (S.sup J) q
  intro a ha b hb R
  obtain ⟨P,hk',hd',hs,hq,ha',hR,hn',hu,hv⟩ := hA a ha b hb R
  refine ⟨P,hk',hd',hs,hq,ha',hR,hn',hu,fun V => ⟨(hv V).1,?_⟩⟩
  intro x hx l hl
  exact ((hv V).2 x hx l (hl.trans (Finset.le_sup hx))).trans (hM x hx l hl)

end Passive.Moment
end
