import Theta398

/-!
# Job 398: 323's slot `gθ_D := (0, ∂θ_D)` and `GBound (disk c ρ) r gθ_D (2√2/m)`

323 PROOF.md:10: `gθ z := Fin.cases 0 (fun j => spatialCoordDeriv θ z j)`.  On a strip point `(z0,z1) ∈ disk c ρ`,
`q_± ∈ slitPlane` (real part `> 0`, since `|w − c| < ρ < |c ∓ a|`), so `∂_j arg q_± = Im(e_j / (w ∓ a))` with
`|e_j| ≤ 1`; hence `|∂_j θ_D| ≤ 1/|w−a| + 1/|w+a| ≤ 2/m ≤ 2√2/m` (295's `L_D`).
No `maxHeartbeats` option.
-/

set_option autoImplicit false

noncomputable section

namespace KWGrad398

open KWA3StaticSlices KWHEntAtoms348 KWR3Grad360 KWMargin378 KWTheta398 Complex

/-- 323's `gθ` slot at `θ_D`: time entry `0`, spatial entries `∂_j θ_D`. -/
def gD (d : KWTargetApproximation.Data) (c : ℝ × ℝ) : SpatialPoint → Fin 4 → ℝ :=
  fun z => Fin.cases (motive := fun _ => ℝ) 0 (fun j : Fin 3 => spatialCoordDeriv (thetaD d c) z j)

/-- Velocity of the complex position `z0 + i z1` along spatial axis `j`. -/
noncomputable def e (j : Fin 3) : ℂ :=
  ((if (0 : Fin 3) = j then 1 else 0 : ℝ) : ℂ) + I * ((if (1 : Fin 3) = j then 1 else 0 : ℝ) : ℂ)

theorem norm_e_le (j : Fin 3) : ‖e j‖ ≤ 1 := by
  fin_cases j <;> simp [e]

theorem hasDerivAt_upd (z : SpatialPoint) (j i : Fin 3) :
    HasDerivAt (fun s => Function.update z j s i) (if i = j then 1 else 0) (z j) := by
  have hf : (fun s => Function.update z j s i) = fun s => if i = j then s else z i := by
    funext s; simp [Function.update_apply]
  rw [hf]
  by_cases h : i = j
  · simp only [h, if_true]; exact hasDerivAt_id _
  · simp only [h, if_false]; exact hasDerivAt_const _ _

theorem hasDerivAt_factor_update (r : ℝ × ℝ) (z : SpatialPoint) (j : Fin 3) :
    HasDerivAt (fun s => KWComplexRootPotential.factor r (Function.update z j s 0) (Function.update z j s 1))
      (e j) (z j) := by
  have h0 := ((hasDerivAt_upd z j 0).sub_const r.1).ofReal_comp
  have h1 := ((hasDerivAt_upd z j 1).sub_const r.2).ofReal_comp
  unfold KWComplexRootPotential.factor e
  exact h0.add (h1.const_mul I)

theorem q_slit (r c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hr : ρ < ‖KWComplexRootPotential.factor r c.1 c.2‖)
    (z : SpatialPoint) (hz : (z 0, z 1) ∈ disk c ρ) : q r c z ∈ slitPlane := by
  have hne : KWComplexRootPotential.factor r c.1 c.2 ≠ 0 := by
    intro h; rw [h, norm_zero] at hr; linarith
  rw [q_eq_295 r c z hne, mem_slitPlane_iff]
  left
  have hlt : ‖KWComplexRootPotential.factor c (z 0) (z 1)‖ < ρ := norm_factor_lt c ρ hρ (z 0, z 1) hz
  have hratio : ‖KWComplexRootPotential.factor c (z 0) (z 1) / KWComplexRootPotential.factor r c.1 c.2‖ < 1 := by
    rw [norm_div, div_lt_one (by linarith)]; linarith
  have h := abs_re_le_norm (KWComplexRootPotential.factor c (z 0) (z 1) / KWComplexRootPotential.factor r c.1 c.2)
  rw [abs_le] at h
  simp only [add_re, one_re]
  linarith [h.1]

/-- `∂_j arg q_r` at a strip point. -/
theorem hasDerivAt_arg_q (r c : ℝ × ℝ) (z : SpatialPoint) (j : Fin 3)
    (hslit : q r c z ∈ slitPlane) :
    HasDerivAt (fun s => arg (q r c (Function.update z j s)))
      ((e j / KWComplexRootPotential.factor r c.1 c.2) / q r c z).im (z j) := by
  have hq : HasDerivAt (fun s => q r c (Function.update z j s)) (e j / KWComplexRootPotential.factor r c.1 c.2)
      (z j) := (hasDerivAt_factor_update r z j).div_const _
  have hq0 : q r c (Function.update z j (z j)) = q r c z := by rw [Function.update_eq_self]
  have hl := hq.clog_real (by rw [hq0]; exact hslit)
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (z j) hl
  have hfun : (Complex.imCLM ∘ fun t => log (q r c (Function.update z j t))) =
      fun s => arg (q r c (Function.update z j s)) := by
    funext s; simp [Complex.log_im]
  rw [hfun, Complex.imCLM_apply, hq0] at hi
  exact hi

theorem deriv_bound (r c : ℝ × ℝ) (z : SpatialPoint) (j : Fin 3) (m : ℝ) (hm : 0 < m)
    (hne : KWComplexRootPotential.factor r c.1 c.2 ≠ 0)
    (hmle : m ≤ ‖KWComplexRootPotential.factor r (z 0) (z 1)‖) :
    |((e j / KWComplexRootPotential.factor r c.1 c.2) / q r c z).im| ≤ 1 / m := by
  have hz0 : KWComplexRootPotential.factor r (z 0) (z 1) ≠ 0 := by
    intro h; rw [h, norm_zero] at hmle; linarith
  have hx : (e j / KWComplexRootPotential.factor r c.1 c.2) / q r c z =
      e j / KWComplexRootPotential.factor r (z 0) (z 1) := by
    unfold q; field_simp
  rw [hx]
  have hpos : 0 < ‖KWComplexRootPotential.factor r (z 0) (z 1)‖ := norm_pos_iff.2 hz0
  calc |(e j / KWComplexRootPotential.factor r (z 0) (z 1)).im|
      ≤ ‖e j / KWComplexRootPotential.factor r (z 0) (z 1)‖ := abs_im_le_norm _
    _ = ‖e j‖ / ‖KWComplexRootPotential.factor r (z 0) (z 1)‖ := norm_div _ _
    _ ≤ 1 / ‖KWComplexRootPotential.factor r (z 0) (z 1)‖ := by
        rw [div_le_div_iff_of_pos_right hpos]; exact norm_e_le j
    _ ≤ 1 / m := one_div_le_one_div_of_le hm hmle

theorem one_le_sqrt_two : (1 : ℝ) ≤ Real.sqrt 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- **(b2)** `GBound (disk c ρ) r gθ_D (2√2/m)` at 378's margin, from `rootFree` of the disk. -/
theorem gBound_disk (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) (r : ℝ) :
    GBound (disk c ρ) r (gD d c) (2 * Real.sqrt 2 / margin d c ρ) := by
  have hm := margin_pos d c ρ hρ hrf
  have hmar := rootMargin_of_disk d c ρ hρ
  have hL0 : 0 ≤ 2 * Real.sqrt 2 / margin d c ρ := div_nonneg (by positivity) hm.le
  have hmin1 := min_le_left ‖KWComplexRootPotential.factor (d.a, 0) c.1 c.2‖
    ‖KWComplexRootPotential.factor (-d.a, 0) c.1 c.2‖
  have hmin2 := min_le_right ‖KWComplexRootPotential.factor (d.a, 0) c.1 c.2‖
    ‖KWComplexRootPotential.factor (-d.a, 0) c.1 c.2‖
  have hmdef : margin d c ρ = min ‖KWComplexRootPotential.factor (d.a, 0) c.1 c.2‖
    ‖KWComplexRootPotential.factor (-d.a, 0) c.1 c.2‖ - ρ := rfl
  have hr1 : ρ < ‖KWComplexRootPotential.factor (d.a, 0) c.1 c.2‖ := by linarith
  have hr2 : ρ < ‖KWComplexRootPotential.factor (-d.a, 0) c.1 c.2‖ := by linarith
  obtain ⟨hne1, hne2⟩ := factor_ne_of_margin d c ρ hρ hm
  intro z hz l
  have hzD : (z 0, z 1) ∈ disk c ρ := hz.1
  refine Fin.cases ?_ (fun j => ?_) l
  · show |(0 : ℝ)| ≤ _
    rw [abs_zero]; exact hL0
  · show |spatialCoordDeriv (thetaD d c) z j| ≤ _
    have h1 := hasDerivAt_arg_q (d.a, 0) c z j (q_slit _ c ρ hρ hr1 z hzD)
    have h2 := hasDerivAt_arg_q (-d.a, 0) c z j (q_slit _ c ρ hρ hr2 z hzD)
    have hsum := ((hasDerivAt_const (z j)
      (arg (KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) c.1 c.2))).add h1).add h2
    have hderiv : spatialCoordDeriv (thetaD d c) z j =
        0 + ((e j / KWComplexRootPotential.factor (d.a, 0) c.1 c.2) / q (d.a, 0) c z).im +
          ((e j / KWComplexRootPotential.factor (-d.a, 0) c.1 c.2) / q (-d.a, 0) c z).im :=
      hsum.deriv
    rw [hderiv]
    have hm1 : margin d c ρ ≤ ‖KWComplexRootPotential.factor (d.a, 0) (z 0) (z 1)‖ :=
      hmar (z 0, z 1) hzD (d.a, 0) (by simp [KWTargetApproximation.roots])
    have hm2 : margin d c ρ ≤ ‖KWComplexRootPotential.factor (-d.a, 0) (z 0) (z 1)‖ :=
      hmar (z 0, z 1) hzD (-d.a, 0) (by simp [KWTargetApproximation.roots])
    have b1 := deriv_bound (d.a, 0) c z j _ hm hne1 hm1
    have b2 := deriv_bound (-d.a, 0) c z j _ hm hne2 hm2
    have hs := one_le_sqrt_two
    have htwo : 2 / margin d c ρ ≤ 2 * Real.sqrt 2 / margin d c ρ := by
      calc 2 / margin d c ρ ≤ Real.sqrt 2 * (2 / margin d c ρ) :=
            le_mul_of_one_le_left (div_pos two_pos hm).le hs
        _ = 2 * Real.sqrt 2 / margin d c ρ := by ring
    have hsplit : 2 / margin d c ρ = 1 / margin d c ρ + 1 / margin d c ρ := by ring
    calc |0 + ((e j / KWComplexRootPotential.factor (d.a, 0) c.1 c.2) / q (d.a, 0) c z).im +
          ((e j / KWComplexRootPotential.factor (-d.a, 0) c.1 c.2) / q (-d.a, 0) c z).im|
        ≤ |((e j / KWComplexRootPotential.factor (d.a, 0) c.1 c.2) / q (d.a, 0) c z).im| +
          |((e j / KWComplexRootPotential.factor (-d.a, 0) c.1 c.2) / q (-d.a, 0) c z).im| := by
          rw [zero_add]; exact abs_add _ _
      _ ≤ 1 / margin d c ρ + 1 / margin d c ρ := add_le_add b1 b2
      _ ≤ 2 * Real.sqrt 2 / margin d c ρ := by rw [← hsplit]; exact htwo

/-- **(b)** on a `diskD1` disk: `ThetaBranch` at `θ_D` and `GBound` at `gθ_D`, `L = 2√2/m`, same `c, ρ` as 378. -/
theorem thetaG_354 (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d)
    (D : Set (ℝ × ℝ)) (hD : KWEnergyStepC3S11Lean245.diskD1 d D) :
    ∃ (c : ℝ × ℝ) (ρ : ℝ), 0 < ρ ∧ D = disk c ρ ∧ 0 < margin d c ρ ∧ RootMargin d D (margin d c ρ) ∧
      ∀ r : ℝ, ThetaBranch d D r (thetaD d c) ∧ GBound D r (gD d c) (2 * Real.sqrt 2 / margin d c ρ) := by
  obtain ⟨c, ρ, hρ, hDe, hm, hmar, hth⟩ := thetaBranch_354 d hsd D hD
  have hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ) := hDe ▸ hD.1
  refine ⟨c, ρ, hρ, hDe, hm, hmar, fun r => ⟨hth r, ?_⟩⟩
  rw [hDe]; exact gBound_disk d c ρ hρ hrf r

end KWGrad398
