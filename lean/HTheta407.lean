import ChiD407
import AOTyped253

/-!
# Job 407 (c): `HTheta D dD (chi_D * thetaD) (2 sqrt 2 / m)` (AOTyped253.lean:68-70)

`SpatialPoint = Fin 3 → ℝ` carries the sup norm, so `‖fderiv‖` is the `ℓ¹` size of the gradient.  Each factor
`arg q_r` has derivative `v ↦ Im ((v 0 + i v 1) / factor_r(z))`, of norm `≤ √2 / m` on the disk (378 margin);
the two factors give `2√2/m`.  On `disk c rho` the cut-off phase equals `thetaD` near every point (`chi_D = 1` on
`B(c, rho + m/4)`), so the fderivs agree there.
-/

set_option autoImplicit false

noncomputable section

namespace KWHTheta407

open KWA3StaticSlices KWHEntAtoms348 KWR3Grad360 KWMargin378 KWTheta398 KWGrad398 KWSeam407 KWChiD407 Complex

/-- The `ℝ`-linear map `v ↦ v 0 + i v 1`. -/
def P : SpatialPoint →L[ℝ] ℂ :=
  ofRealCLM.comp (ContinuousLinearMap.proj (0 : Fin 3)) +
    Complex.I • ofRealCLM.comp (ContinuousLinearMap.proj (1 : Fin 3))

theorem P_apply (v : SpatialPoint) : P v = (v 0 : ℂ) + I * (v 1 : ℂ) := rfl

theorem norm_P_le (v : SpatialPoint) : ‖P v‖ ≤ Real.sqrt 2 * ‖v‖ := by
  rw [P_apply]
  have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
  have h1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
  have hsq : ‖(v 0 : ℂ) + I * (v 1 : ℂ)‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  have a0 : v 0 ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_abs (v 0), abs_nonneg (v 0)]
  have a1 : v 1 ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_abs (v 1), abs_nonneg (v 1)]
  calc ‖(v 0 : ℂ) + I * (v 1 : ℂ)‖ = Real.sqrt (‖(v 0 : ℂ) + I * (v 1 : ℂ)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by rw [hsq]
    _ ≤ Real.sqrt (2 * ‖v‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt 2 * ‖v‖ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hv]

theorem q_hasFDerivAt (r c : ℝ × ℝ) (z : SpatialPoint) :
    HasFDerivAt (q r c) ((KWComplexRootPotential.factor r c.1 c.2)⁻¹ • P) z := by
  have hP : HasFDerivAt (fun w : SpatialPoint => P w + (((-r.1 : ℝ) : ℂ) + I * ((-r.2 : ℝ) : ℂ))) P z :=
    P.hasFDerivAt.add_const _
  have h := hP.const_smul (KWComplexRootPotential.factor r c.1 c.2)⁻¹
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  simp only [q, KWComplexRootPotential.factor, P_apply, smul_eq_mul]
  push_cast
  ring

/-- Derivative of `arg ∘ q_r` at `z`. -/
def argDer (r c : ℝ × ℝ) (z : SpatialPoint) : SpatialPoint →L[ℝ] ℝ :=
  imCLM.comp (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (q r c z)⁻¹).restrictScalars ℝ).comp
    ((KWComplexRootPotential.factor r c.1 c.2)⁻¹ • P))

theorem arg_q_hasFDerivAt (r c : ℝ × ℝ) (z : SpatialPoint) (h : q r c z ∈ slitPlane) :
    HasFDerivAt (fun w => arg (q r c w)) (argDer r c z) z := by
  have hl : HasFDerivAt Complex.log
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (q r c z)⁻¹).restrictScalars ℝ) (q r c z) :=
    ((Complex.hasStrictDerivAt_log h).hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have hc := imCLM.hasFDerivAt.comp z (hl.comp z (q_hasFDerivAt r c z))
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  simp [Complex.log_im]

theorem argDer_norm (r c : ℝ × ℝ) (z : SpatialPoint) (hF : KWComplexRootPotential.factor r c.1 c.2 ≠ 0)
    (m : ℝ) (hm : 0 < m) (hmle : m ≤ ‖KWComplexRootPotential.factor r (z 0) (z 1)‖) :
    ‖argDer r c z‖ ≤ Real.sqrt 2 / m := by
  have hz0 : KWComplexRootPotential.factor r (z 0) (z 1) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hmle; linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have key : argDer r c z v =
      ((KWComplexRootPotential.factor r c.1 c.2)⁻¹ * P v * (q r c z)⁻¹).im := rfl
  have hx : (KWComplexRootPotential.factor r c.1 c.2)⁻¹ * P v * (q r c z)⁻¹ =
      P v / KWComplexRootPotential.factor r (z 0) (z 1) := by
    unfold q
    field_simp
  rw [key, hx, Real.norm_eq_abs]
  have hpos : 0 < ‖KWComplexRootPotential.factor r (z 0) (z 1)‖ := norm_pos_iff.2 hz0
  calc |(P v / KWComplexRootPotential.factor r (z 0) (z 1)).im|
      ≤ ‖P v / KWComplexRootPotential.factor r (z 0) (z 1)‖ := abs_im_le_norm _
    _ = ‖P v‖ / ‖KWComplexRootPotential.factor r (z 0) (z 1)‖ := norm_div _ _
    _ ≤ Real.sqrt 2 * ‖v‖ / m := by
        gcongr
        exact norm_P_le v
    _ = Real.sqrt 2 / m * ‖v‖ := by ring

/-- `‖fderiv thetaD z‖ ≤ 2√2/m` on the disk. -/
theorem thetaD_fderiv_norm (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) (z : SpatialPoint) (hz : (z 0, z 1) ∈ disk c ρ) :
    ‖fderiv ℝ (thetaD d c) z‖ ≤ 2 * Real.sqrt 2 / margin d c ρ := by
  have hm := margin_pos d c ρ hρ hrf
  obtain ⟨h1, h2⟩ := factor_gt d c ρ hρ hrf
  have s1 := q_slit (d.a, 0) c ρ hρ (by linarith) z hz
  have s2 := q_slit (-d.a, 0) c ρ hρ (by linarith) z hz
  obtain ⟨hne1, hne2⟩ := factor_ne_of_margin d c ρ hρ hm
  have hmar := rootMargin_of_disk d c ρ hρ
  have hm1 : margin d c ρ ≤ ‖KWComplexRootPotential.factor (d.a, 0) (z 0) (z 1)‖ :=
    hmar (z 0, z 1) hz (d.a, 0) (by simp [KWTargetApproximation.roots])
  have hm2 : margin d c ρ ≤ ‖KWComplexRootPotential.factor (-d.a, 0) (z 0) (z 1)‖ :=
    hmar (z 0, z 1) hz (-d.a, 0) (by simp [KWTargetApproximation.roots])
  have b1 := argDer_norm (d.a, 0) c z hne1 _ hm hm1
  have b2 := argDer_norm (-d.a, 0) c z hne2 _ hm hm2
  have hD : HasFDerivAt (thetaD d c) (0 + argDer (d.a, 0) c z + argDer (-d.a, 0) c z) z :=
    ((hasFDerivAt_const _ z).add (arg_q_hasFDerivAt _ c z s1)).add (arg_q_hasFDerivAt _ c z s2)
  rw [hD.fderiv, zero_add]
  calc ‖argDer (d.a, 0) c z + argDer (-d.a, 0) c z‖
      ≤ ‖argDer (d.a, 0) c z‖ + ‖argDer (-d.a, 0) c z‖ := norm_add_le _ _
    _ ≤ Real.sqrt 2 / margin d c ρ + Real.sqrt 2 / margin d c ρ := add_le_add b1 b2
    _ = 2 * Real.sqrt 2 / margin d c ρ := by ring

/-- On `disk c rho` the cut-off phase has the same `fderiv` as `thetaD`. -/
theorem thetaChi_fderiv (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) (z : SpatialPoint) (hz : (z 0, z 1) ∈ disk c ρ) :
    fderiv ℝ (thetaChi d c ρ hρ hrf) z = fderiv ℝ (thetaD d c) z := by
  have hm := margin_pos d c ρ hρ hrf
  have hU : IsOpen ((fun w : SpatialPoint => (w 0, w 1)) ⁻¹' disk c (ρ + margin d c ρ / 4)) :=
    (by fun_prop : Continuous fun w : SpatialPoint => (w 0, w 1)).isOpen_preimage _ (disk_open c _)
  have hzU : z ∈ (fun w : SpatialPoint => (w 0, w 1)) ⁻¹' disk c (ρ + margin d c ρ / 4) :=
    disk_sub c ρ _ hρ hm hz
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hU.mem_nhds hzU] with w hw
  exact thetaChi_eq d c ρ hρ hrf w hw

/-- **(c) HTheta at the typed cut-off phase** `chi_D * thetaD`, slope `2√2/m`. -/
theorem hTheta_chiD (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) (dD : ℝ) (hdD : 0 < dD) :
    KWEnergyStepC3AOTyped253.HTheta (disk c ρ) dD (thetaChi d c ρ hρ hrf) (2 * Real.sqrt 2 / margin d c ρ) := by
  have hm := margin_pos d c ρ hρ hrf
  refine ⟨hdD, div_nonneg (by positivity) hm.le, thetaChi_contDiff d c ρ hρ hrf, fun z hz => ?_⟩
  rw [thetaChi_fderiv d c ρ hρ hrf z hz.1]
  exact thetaD_fderiv_norm d c ρ hρ hrf z hz.1

/-- Consumer form on every `diskD1` disk: HTheta, ThetaBranch and GBound at one typed `chi_D * thetaD`. -/
theorem hTheta_diskD1 (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ))
    (hD : KWEnergyStepC3S11Lean245.diskD1 d D) (dD : ℝ) (hdD : 0 < dD) :
    ∃ (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)),
      D = disk c ρ ∧
      KWEnergyStepC3AOTyped253.HTheta D dD (thetaChi d c ρ hρ hrf) (2 * Real.sqrt 2 / margin d c ρ) ∧
      ThetaBranch d D dD (thetaChi d c ρ hρ hrf) ∧
      GBound D dD (gSlot (thetaChi d c ρ hρ hrf)) (2 * Real.sqrt 2 / margin d c ρ) := by
  obtain ⟨hrf, c, ρ, hρ, rfl⟩ := hD
  exact ⟨c, ρ, hρ, hrf, rfl, hTheta_chiD d c ρ hρ hrf dD hdD, (thetaChi_rows d c ρ hρ hrf dD).1,
    (thetaChi_rows d c ρ hρ hrf dD).2⟩

end KWHTheta407
