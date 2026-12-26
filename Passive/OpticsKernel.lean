import Passive.PhysDrive

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}
namespace Optic

/- The two choices of monopole have the same leading coefficient. -/
theorem mono_cap (h : n ≠ 2) (a : ℝ) : monoWt n a = (cap n a : ℂ) := by
  simp [monoWt, cap, h]

theorem mono_lim (hn : 2 ≤ n) :
    Tendsto (fun a : ℝ => monoWt n a / (cap n a : ℂ)) (𝓝[>] 0)
      (𝓝 (if n = 2 then 0 else 1)) := by
  by_cases h : n = 2
  · subst n
    simp [monoWt]
  rw [if_neg h]
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with a ha
  rw [mono_cap h, div_self (Complex.ofReal_ne_zero.mpr (capPos hn ha.1 ha.2).ne')]

theorem cent_lim (R : Radial n k) :
    Tendsto (fun a : ℝ => centWt R a / (cap n a : ℂ)) (𝓝[>] 0)
      (𝓝 (if n = 2 then 1 else 0)) := by
  by_cases h : n = 2
  · have he := (R.nearTwo h).inv₀ one_ne_zero
    rw [inv_one] at he
    rw [if_pos h]
    apply he.congr'
    filter_upwards with a
    simp [centWt, cap, h, div_eq_mul_inv, mul_comm]
  simp [centWt,h]

theorem dip_lim (hn : 2 ≤ n) :
    Tendsto (fun a : ℝ => dipWt n a / (cap n a : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  by_cases h : n = 2
  · subst n
    have he := (tendsto_log_mul_rpow_nhdsGT_zero one_pos).ofReal.const_mul (2:ℂ)
    simpa [dipWt, cap, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using he
  have h2 : 2 < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
  have hne : (n:ℂ)-2 ≠ 0 := by exact_mod_cast (sub_pos.mpr h2).ne'
  have he : Tendsto (fun a : ℝ => (a:ℂ)) (𝓝[>] 0) (𝓝 0) :=
    by simpa using (Complex.continuous_ofReal.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  have ht := he.const_mul ((-2:ℂ)/((n:ℂ)-2))
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hp := Complex.ofReal_ne_zero.mpr (show 0 < a from ha).ne'
  rw [← mono_cap h, monoWt, dipWt, show n - 1 = n - 2 + 1 by omega, pow_succ]
  field_simp

theorem scale_mul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (((r/s)^spread n : ℝ) : ℂ) * cis (-k) (r-s) * outgoingScale n k s =
      outgoingScale n k r := by
  rw [outgoingScale, outgoingScale, mul_mul_mul_comm, ← cisAdd, sub_add_cancel,
    ← Complex.ofReal_mul, Real.div_rpow hr.le hs.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs _).ne']

variable {ι : Type*} {l : Filter ι} {b : ι → Ball n} {x : ι → Point n}

theorem scale_smallshift {g : ℝ → ℂ} {c : ℂ} {r s : ι → ℝ}
    (hr : Tendsto r l atTop) (hd : Tendsto (fun i => r i - s i) l (𝓝 0))
    (hg : Tendsto (fun t => outgoingScale n k t * g t) atTop (𝓝 c)) :
    Tendsto (fun i => outgoingScale n k (r i) * g (s i)) l (𝓝 c) := by
  have hs : Tendsto s l atTop := by
    apply (hr.atTop_add hd.neg).congr'
    exact Eventually.of_forall fun i => by ring
  have hrb : ∀ᶠ i in l, |r i - s i| ≤ 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hd 1 one_pos] with i hi
    simpa [Real.dist_eq] using hi.le
  have hp := ((ratioOne hrb hs).rpow_const (p:=spread n) (.inl one_ne_zero)).ofReal
  have ht := (hp.mul (((cisCont (-k)).tendsto 0).comp hd)).mul (hg.comp hs)
  rw [Real.one_rpow,Complex.ofReal_one,cisZero,one_mul,one_mul] at ht
  apply ht.congr'
  filter_upwards [hr.eventually (eventually_gt_atTop 0),
    hs.eventually (eventually_gt_atTop 0)] with i hri hsi
  simp only [Function.comp_apply]
  rw [← mul_assoc,scale_mul hri hsi]

theorem rim_shift (ha : Tendsto (fun i => (b i).radius) l (𝓝[>] 0))
    (u : ι → Sph n) (x : ι → Point n) :
    Tendsto (fun i => euclidean (x i-(b i).center) -
      euclidean (x i-rim (b i) (u i).val)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_nhdsWithin_iff.mp ha).1
  intro i
  rw [Real.norm_eq_abs, abs_sub_comm, ← onrim (b i) (u i)]
  have h := ediff (x i - (b i).center) (rim (b i) (u i).val - (b i).center)
  simpa only [sub_sub_sub_cancel_right] using h

theorem outside_ev (ha : Tendsto (fun i => (b i).radius) l (𝓝[>] 0))
    (hr : Tendsto (fun i => euclidean (x i-(b i).center)) l atTop) :
    ∀ᶠ i in l, x i ∈ outside (b i) := by
  filter_upwards [ha.eventually (Ioo_mem_nhdsGT one_pos),hr.eventually (eventually_ge_atTop 1)]
    with i hi ht
  exact hi.2.trans_le ht

def normalized (R : Radial n k) (b : Ball n) (u : Sph n) (x : Point n) : ℂ :=
  outgoingScale n k (euclidean (x-b.center)) * free R b u.val x / (cap n b.radius : ℂ)

theorem dipole (hn : 2 ≤ n) (R : Radial n k)
    (ha : Tendsto (fun i => (b i).radius) l (𝓝[>] 0))
    (hr : Tendsto (fun i => euclidean (x i-(b i).center)) l atTop) (u : ι → Sph n) :
    Tendsto (fun i => dipWt n (b i).radius / (cap n (b i).radius : ℂ) *
      (outgoingScale n k (euclidean (x i-(b i).center)) *
        D (u i).val (pole R (rim (b i) (u i).val)) (x i))) l (𝓝 0) := by
  have hd := ((dip_lim hn).comp ha).mul (scale_smallshift hr (rim_shift ha u x) R.farD)
  rw [zero_mul] at hd
  have hdot : ∀ᶠ i in l,
      ‖(dot (ray (x i - rim (b i) (u i).val)) (u i).val : ℂ)‖ ≤ 1 := by
    filter_upwards [outside_ev ha hr] with i hi
    rw [Complex.norm_real, Real.norm_eq_abs]
    apply (cs _ _).trans
    rw [rayLen (rimAway hi (u i)), ue, mul_one]
  apply (vanMul hdot hd).congr'
  filter_upwards [outside_ev ha hr] with i hi
  simp only [Function.comp_apply, pole_d R (rimAway hi (u i))]
  ring

theorem free_lim (hn : 2 ≤ n) (R : Radial n k)
    (ha : Tendsto (fun i => (b i).radius) l (𝓝[>] 0))
    (hr : Tendsto (fun i => euclidean (x i-(b i).center)) l atTop) (u : ι → Sph n) :
    Tendsto (fun i => normalized R (b i) (u i) (x i)) l (𝓝 R.c) := by
  have hm := ((mono_lim hn).comp ha).mul (scale_smallshift hr (rim_shift ha u x) R.far)
  have hc := ((cent_lim R).comp ha).mul (R.far.comp hr)
  have ht := ((dipole hn R ha hr u).add hm).add hc
  have he : (0:ℂ) + (if n=2 then 0 else 1) * R.c + (if n=2 then 1 else 0) * R.c =
      R.c := by split <;> simp
  rw [he] at ht
  apply ht.congr'
  filter_upwards with i
  simp only [Function.comp_apply,normalized,free,pole]
  ring

/- One filter for all joint limits. The auxiliary index can include any parameters. -/
def joint (b : ι → Ball n) (r : ι → ℝ) : Filter ι :=
  comap (fun i => min (b i).radius⁻¹ (r i)) atTop

theorem shrinking (b : ι → Ball n) (r : ι → ℝ) :
    Tendsto (fun i => (b i).radius) (joint b r) (𝓝[>] 0) := by
  have ht : Tendsto (fun i => (b i).radius⁻¹) (joint b r) atTop :=
    tendsto_atTop_mono (fun i => min_le_left (b i).radius⁻¹ (r i)) tendsto_comap
  simpa [Function.comp_def] using (tendsto_inv_atTop_nhdsGT_zero.comp ht)

theorem receding (b : ι → Ball n) (r : ι → ℝ) : Tendsto r (joint b r) atTop :=
  tendsto_atTop_mono (fun i => min_le_right (b i).radius⁻¹ (r i)) tendsto_comap

theorem thresholds {b : ι → Ball n} {r : ι → ℝ} {P : ι → Prop}
    (h : ∀ᶠ i in joint b r, P i) :
    ∃ a₀ M : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ 0 < M ∧
      ∀ i, (b i).radius < a₀ → M ≤ r i → P i := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (eventually_comap.mp h)
  let T := max 1 K
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨T⁻¹,T,inv_pos.mpr hT,inv_le_one_of_one_le₀ (le_max_left _ _),hT,?_⟩
  intro i ha hr
  have hb : T ≤ (b i).radius⁻¹ := by
    rw [← inv_inv T]
    simpa only [one_div] using one_div_le_one_div_of_le (b i).radius_pos ha.le
  exact hK _ ((le_max_right _ _).trans (le_min hb hr)) i rfl

theorem uniform_free (hn : 2 ≤ n) (R : Radial n k) :
    ∃ a₀ M : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ 0 < M ∧
      ∀ b : Ball n, b.radius < a₀ → ∀ x : Point n, M ≤ euclidean (x-b.center) →
        ∀ u : Sph n, ‖normalized R b u x‖ ≤ ‖R.c‖ + 1 := by
  let A := Ball n × Point n × Sph n
  let r (p : A) := euclidean (p.2.1 - p.1.center)
  let b (p : A) := p.1
  let x (p : A) := p.2.1
  let u (p : A) := p.2.2
  have h := free_lim hn R (x:=x) (shrinking b r) (receding b r) u
  have ev : ∀ᶠ i in joint b r, ‖normalized R (b i) (u i) (x i)‖ ≤ ‖R.c‖ + 1 :=
    (h.norm.eventually (gt_mem_nhds (lt_add_one _))).mono (fun _ hi => hi.le)
  obtain ⟨a₀,M,h₀,h₁,hM,hb⟩ := thresholds ev
  exact ⟨a₀,M,h₀,h₁,hM,fun B ha X hr U => hb (B,X,U) ha hr⟩

theorem point_bound (hn : 2 ≤ n) (R : Radial n k) {b : Ball n} {x : Point n}
    (ha : b.radius < 1) (hr : 0 < euclidean (x-b.center)) {u : Sph n}
    (h : ‖normalized R b u x‖ ≤ ‖R.c‖ + 1) :
    ‖free R b u.val x‖ ≤
      (‖R.c‖ + 1) * cap n b.radius / euclidean (x-b.center) ^ spread n := by
  have hp := capPos hn b.radius_pos ha
  rw [normalized, norm_div, norm_mul, scaleNorm _ _ hr.le,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, div_le_iff₀ hp] at h
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hr _), mul_comm]
  exact h

end Optic

theorem optics_bound (hn : 2 ≤ n) (hk : 0 < k) (R : Radial n k) (S : SphereData n) :
    ∃ a₀ M : ℝ, 0 < a₀ ∧ 0 < M ∧
      ∀ b : Ball n, b.radius < a₀ → ∀ x : Point n, M ≤ euclidean (x-b.center) →
        ∀ φ ψ : Density n, ‖avg S φ (surface R b) x - avg S ψ (surface R b) x‖ ≤
          ((‖R.c‖ + 1) * cap n b.radius / euclidean (x-b.center) ^ spread n) * ‖φ-ψ‖ := by
  obtain ⟨a₀,M,h₀,h₁,hM,h⟩ := Optic.uniform_free hn R
  refine ⟨a₀,max (1+k) M,h₀,hM.trans_le (le_max_right _ _),?_⟩
  intro b ha x hr φ ψ
  have hx : x ∈ outside b := (ha.trans_le h₁).trans_le
    ((le_add_of_nonneg_right hk.le).trans ((le_max_left _ _).trans hr))
  rw [(surfaceFamily R b).avgSub S φ hx ψ]
  apply avgBound
  intro u
  exact Optic.point_bound hn R (ha.trans_le h₁) (b.radius_pos.trans hx)
    (h b ha x ((le_max_right _ _).trans hr) u)

end Layer
end Physical
end Passive
end
