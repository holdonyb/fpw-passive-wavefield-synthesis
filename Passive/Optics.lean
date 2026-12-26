import Passive.OpticsKernel

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ContDiff
open Complex (I)

namespace Passive
namespace Physical
namespace Layer
variable {n : ℕ} {k : ℝ}
namespace Optic

/- Uniform path-length correction for a distant source and a bounded receiver. -/
variable {ι : Type*} {l : Filter ι} {b : ι → Ball n} {x y : ι → Point n}
  {d : Point n} {B : ℝ}

def pathErr (x y : Point n) : ℝ :=
  euclidean (x-y) - euclidean y + dot (ray y) x

def numer (x y : Point n) : ℝ :=
  euclidean x ^ 2 + dot (ray y) x * (euclidean (x-y) - euclidean y)

theorem path_identity (x y : Point n) (hy : 0 < euclidean y) :
    pathErr x y = numer x y / (euclidean (x-y) + euclidean y) := by
  have hdot : euclidean y * dot (ray y) x = dot y x := by
    rw [← Runge.dot_smul, rayMul hy]
  have hs : euclidean (x-y) ^ 2 =
      euclidean x ^ 2 - 2 * dot y x + euclidean y ^ 2 := by
    rw [euclidean_sq,euclidean_sq,euclidean_sq,dotMinus,dotDiff,dotDiff,Runge.dot_comm x y]
    ring
  rw [pathErr,numer,eq_div_iff (add_pos_of_nonneg_of_pos (enn _) hy).ne']
  linarith

theorem path_bound (x y : Point n) (hy : 0 < euclidean y) (hx : euclidean x ≤ B) :
    |numer x y| ≤ 2*B^2 := by
  have hc : |dot (ray y) x| ≤ B := (cs _ _).trans (by rw [rayLen hy,one_mul]; exact hx)
  have he : |euclidean (x-y) - euclidean y| ≤ B := by
    rw [ecomm]
    exact (ediff _ _).trans hx
  rw [numer]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (sq_nonneg _), abs_mul]
  have hm := mul_le_mul hc he (abs_nonneg _) ((enn x).trans hx)
  nlinarith [pow_le_pow_left₀ (enn x) hx 2]

theorem receiver_far (hy : Tendsto (fun i => euclidean (y i)) l atTop)
    (hx : ∀ᶠ i in l, euclidean (x i) ≤ B) :
    Tendsto (fun i => euclidean (x i-y i)) l atTop :=
  (farSub hy hx).congr' (Eventually.of_forall fun _ => ecomm _ _)

theorem receiver_ratio (hy : Tendsto (fun i => euclidean (y i)) l atTop)
    (hx : ∀ᶠ i in l, euclidean (x i) ≤ B) :
    Tendsto (fun i => euclidean (y i) / euclidean (x i-y i)) l (𝓝 1) :=
  (farRatio hy hx).congr' (Eventually.of_forall fun _ => by rw [ecomm])

theorem correction_lim (hy : Tendsto (fun i => euclidean (y i)) l atTop)
    (hx : ∀ᶠ i in l, euclidean (x i) ≤ B) :
    Tendsto (fun i => pathErr (x i) (y i)) l (𝓝 0) := by
  have hb : ∀ᶠ i in l, |numer (x i) (y i)| ≤ 2*B^2 := by
    filter_upwards [hy.eventually (eventually_gt_atTop 0),hx] with i hi h
    exact path_bound _ _ hi h
  apply (vanDiv hb ((receiver_far hy hx).atTop_add_atTop hy)).congr'
  filter_upwards [hy.eventually (eventually_gt_atTop 0)] with i hi
  exact (path_identity _ _ hi).symm

def incidentErr (d : Point n) (b : Ball n) (u : Sph n) : ℝ :=
  dot d (rim b u.val - b.center)

theorem incident_lim (hd : dot d d = 1)
    (ha : Tendsto (fun i => (b i).radius) l (𝓝[>] 0)) (u : ι → Sph n) :
    Tendsto (fun i => incidentErr d (b i) (u i)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_nhdsWithin_iff.mp ha).1
  intro i
  rw [Real.norm_eq_abs, incidentErr]
  exact (cs _ _).trans (by rw [show euclidean d = 1 from ue ⟨d,hd⟩, one_mul, onrim])

def adjusted (R : Radial n k) (d : Point n) (b : Ball n) (u : Sph n) (x : Point n) : ℂ :=
  (((euclidean b.center / euclidean (x-b.center)) ^ spread n : ℝ) : ℂ) *
    cis k (pathErr x b.center + incidentErr d b u) * normalized R b u x

theorem adjusted_lim (hn : 2 ≤ n) (R : Radial n k) (hd : dot d d = 1)
    (ha : Tendsto (fun i => (b i).radius) l (𝓝[>] 0))
    (hy : Tendsto (fun i => euclidean (b i).center) l atTop)
    (hx : ∀ᶠ i in l, euclidean (x i) ≤ B) (u : ι → Sph n) :
    Tendsto (fun i => adjusted R d (b i) (u i) (x i)) l (𝓝 R.c) := by
  have hr := ((receiver_ratio hy hx).rpow_const (p:=spread n) (.inl one_ne_zero)).ofReal
  have hdif := (correction_lim hy hx).add (incident_lim hd ha u)
  rw [zero_add] at hdif
  have hp := ((cisCont k).tendsto 0).comp hdif
  have ht := (hr.mul hp).mul (free_lim hn R ha (receiver_far hy hx) u)
  rw [Real.one_rpow,Complex.ofReal_one,cisZero,one_mul,one_mul] at ht
  exact ht

theorem uniform_adjusted (hn : 2 ≤ n) (R : Radial n k) (hd : dot d d = 1) (B : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ a₀ M : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ 0 < M ∧ ∀ b : Ball n, b.radius < a₀ →
      M ≤ euclidean b.center → ∀ x : Point n, euclidean x ≤ B → ∀ u : Sph n,
        ‖R.c - adjusted R d b u x‖ ≤ η := by
  let A := Ball n × Sph n × {x : Point n // euclidean x ≤ B}
  let r (p : A) := euclidean p.1.center
  let b (p : A) := p.1
  let x (p : A) := p.2.2.val
  let u (p : A) := p.2.1
  have hx : ∀ᶠ i in joint b r, euclidean (x i) ≤ B :=
    Eventually.of_forall fun i => i.2.2.property
  have h := adjusted_lim hn R hd (shrinking b r) (receding b r) hx u
  have ev : ∀ᶠ i in joint b r, ‖R.c - adjusted R d (b i) (u i) (x i)‖ ≤ η := by
    filter_upwards [Metric.tendsto_nhds.mp h η hη] with i hi
    rw [norm_sub_rev,← dist_eq_norm]
    exact hi.le
  obtain ⟨a₀,M,h₀,h₁,hM,hb⟩ := thresholds ev
  exact ⟨a₀,M,h₀,h₁,hM,fun D ha hr X hX U => hb (D,U,⟨X,hX⟩) ha hr⟩

def phase (k : ℝ) (d y x : Point n) :=
  cis k (euclidean y) * planeWave k d y * planeWave k (-ray y) x

theorem phase_norm (k : ℝ) (d y x : Point n) : ‖phase k d y x‖ = 1 := by
  rw [phase,norm_mul,norm_mul,cisNorm,planeNorm,planeNorm,one_mul,one_mul]

theorem phase_mul (k : ℝ) (d x : Point n) (b : Ball n) (u : Sph n) :
    phase k d b.center x * cis k (pathErr x b.center + incidentErr d b u) *
      cis (-k) (euclidean (x-b.center)) = planeWave k d (rim b u.val) := by
  rw [phase,planeCis,planeCis,planeCis,cisNeg,← cisAdd,← cisAdd,← cisAdd,← cisAdd,
    pathErr,incidentErr,dotDiff]
  rw [show dot (-ray b.center) x = -dot (ray b.center) x by simp [dot,Finset.sum_neg_distrib]]
  congr 1
  ring

def amp (n : ℕ) (W r : ℝ) : ℂ := (((W/r)^spread n : ℝ) : ℂ)

theorem amp_mul {W s r : ℝ} (hW : 0 < W) (hs : 0 < s) (hr : 0 < r) :
    amp n W s * amp n s r * ((r ^ spread n : ℝ):ℂ) = ((W ^ spread n : ℝ):ℂ) := by
  rw [amp, amp, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Real.div_rpow hW.le hs.le, Real.div_rpow hs.le hr.le, mul_assoc,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne',
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs _).ne']

theorem focus_eq (k : ℝ) (d : Point n) (W : ℝ) (y x : Point n) :
    focus k d W y x = amp n W (euclidean y) * phase k d y x := by
  unfold focus amp phase
  ring

theorem focus_norm (k : ℝ) (d : Point n) {W : ℝ} (hW : 0 < W) (y x : Point n) :
    ‖focus k d W y x‖ = (W / euclidean y) ^ spread n := by
  rw [focus_eq,norm_mul,phase_norm,mul_one,amp,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (div_nonneg hW.le (enn _)) _)]

theorem adjust_identity (hn : 2 ≤ n) (R : Radial n k)
    (d : Point n) {x : Point n} {b : Ball n} (u : Sph n) {W : ℝ}
    (ha : b.radius < 1) (hy : 0 < euclidean b.center)
    (hr : 0 < euclidean (x-b.center)) (hW : 0 < W) :
    (cap n b.radius : ℂ) * focus k d W b.center x * adjusted R d b u x =
      ((W ^ spread n : ℝ) : ℂ) * (planeWave k d (rim b u.val) * free R b u.val x) := by
  have hc := Complex.ofReal_ne_zero.mpr (capPos hn b.radius_pos ha).ne'
  calc
    _ = (amp n W (euclidean b.center) * amp n (euclidean b.center) (euclidean (x-b.center)) *
          ((euclidean (x-b.center) ^ spread n : ℝ) : ℂ)) *
        ((phase k d b.center x * cis k (pathErr x b.center + incidentErr d b u) *
          cis (-k) (euclidean (x-b.center))) * free R b u.val x) := by
        rw [focus_eq]
        unfold adjusted normalized outgoingScale amp
        field_simp
    _ = _ := by rw [amp_mul hW hy hr, phase_mul]

theorem point_focus (hn : 2 ≤ n) (R : Radial n k)
    (d : Point n) {x : Point n} {b : Ball n} (u : Sph n) {W η : ℝ}
    (ha : b.radius < 1) (hy : 0 < euclidean b.center)
    (hr : 0 < euclidean (x-b.center)) (hW : 0 < W) (hW' : W ≤ 2*euclidean b.center)
    (h : ‖R.c - adjusted R d b u x‖ ≤ η / (2:ℝ) ^ spread n) :
    ‖((W ^ spread n : ℝ) : ℂ) * (drive k d b u * free R b u.val x) +
        (cap n b.radius : ℂ) * R.c * focus k d W b.center x‖ ≤ cap n b.radius * η := by
  have he : ((W ^ spread n : ℝ) : ℂ) * (drive k d b u * free R b u.val x) +
        (cap n b.radius : ℂ) * R.c * focus k d W b.center x =
      (cap n b.radius : ℂ) * (focus k d W b.center x * (R.c - adjusted R d b u x)) := by
    rw [show drive k d b u = -planeWave k d (rim b u.val) from rfl,
      neg_mul, mul_neg, ← adjust_identity hn R d u ha hy hr hW]
    ring
  have hp := capPos hn b.radius_pos ha
  rw [he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp, focus_norm k d hW]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have ht := Real.rpow_le_rpow (div_nonneg hW.le hy.le)
    ((div_le_iff₀ hy).mpr hW') (spreadPos hn).le
  apply (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans
  rw [mul_comm]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) (spread n))).mp h

theorem avg_add (R : Radial n k) (S : SphereData n)
    {b : Ball n} {x : Point n} (hx : x ∈ outside b) (φ : Density n)
    {A z : ℂ} {C : ℝ} (h : ∀ u : Sph n, ‖A * (φ u * free R b u.val x) + z‖ ≤ C) :
    ‖A * avg S φ (surface R b) x + z‖ ≤ C := by
  letI := S.prob
  have hi : Integrable (fun u : Sph n => φ u * free R b u.val x) S.μ :=
    cInt S (φ.continuous.mul ((surfaceFamily R b).cont hx))
  have he : A * avg S φ (surface R b) x + z =
      ∫ u : Sph n, A * (φ u * free R b u.val x) + z ∂S.μ := by
    rw [integral_add (hi.const_mul A) (integrable_const z), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    rfl
  rw [he]
  exact probNorm S h

end Optic

theorem optics_focus (hn : 2 ≤ n) (hk : 0 < k) (R : Radial n k) (S : SphereData n)
    {d : Point n} (hd : dot d d = 1) {B η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    ∃ a₀ M : ℝ, 0 < a₀ ∧ 0 < M ∧
      ∀ b : Ball n, b.radius < a₀ → M ≤ euclidean b.center →
        ∀ W : ℝ, 0 < W → W ≤ 2 * euclidean b.center →
        ∀ x : Point n, euclidean x ≤ B →
         ‖((W ^ spread n : ℝ) : ℂ) * avg S (drive k d b) (surface R b) x +
             (cap n b.radius : ℂ) * R.c * focus k d W b.center x‖ ≤ cap n b.radius * η := by
  have hsmall : 0 < η / (2:ℝ)^spread n :=
    div_pos hη (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨a₀,M,h₀,h₁,hM,h⟩ := Optic.uniform_adjusted hn R hd B hsmall
  refine ⟨a₀,max M (B+1+k),h₀,hM.trans_le (le_max_left _ _),?_⟩
  intro b ha hy W hW hw x hx
  have hb := ha.trans_le h₁
  have hy' := (le_max_right _ _).trans hy
  have ho : x ∈ outside b := by
    change b.radius < euclidean (x-b.center)
    rw [ecomm]
    exact lt_of_lt_of_le (by linarith : b.radius < euclidean b.center - euclidean x) (elower _ _)
  apply Optic.avg_add R S ho
  intro u
  exact Optic.point_focus hn R d u hb (by linarith) (b.radius_pos.trans ho)
    hW hw (h b ha ((le_max_left _ _).trans hy) x hx u)

end Layer
end Physical
end Passive
end
