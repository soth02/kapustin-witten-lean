import Input2ConePairing485
import Input2PrincipalIBP481
import Input2ConePolar483

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff InnerProductSpace BigOperators

namespace Input2PrincipalSymmetric485

/-- The radial cutoff used by the assembly: the Mathlib smooth bump centred at `1`
with inner radius `1/4` and outer radius `1/2`. -/
noncomputable def bump : ContDiffBump (1 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

theorem bump_contDiff : ContDiff ℝ ∞ (⇑bump : ℝ → ℝ) := bump.contDiff

theorem bump_tsupport : tsupport (⇑bump : ℝ → ℝ) ⊆ Set.Icc (1 / 2 : ℝ) 2 := by
  rw [bump.tsupport_eq, Real.closedBall_eq_Icc]
  show Set.Icc (1 - 1 / 2 : ℝ) (1 + 1 / 2) ⊆ Set.Icc (1 / 2 : ℝ) 2
  exact Set.Icc_subset_Icc (by norm_num) (by norm_num)

theorem bump_one : (⇑bump : ℝ → ℝ) 1 ≠ 0 := by
  rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by
    show (0 : ℝ) ≤ 1 / 4
    norm_num))]
  norm_num

theorem principal_symmetric (f g : Euc3 → CValue) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hKf : tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    (hKg : tsupport (fun n : Sphere3 => g (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) :
    ∫ n, ⟪∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
        (fderiv ℝ f (n : Euc3) ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))),
      g (n : Euc3)⟫_ℂ ∂((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) =
    ∫ n, ⟪f (n : Euc3), ∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC
        (fun i => (n : Euc3) i) j
        (fderiv ℝ g (n : Euc3) ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))⟫_ℂ
      ∂((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) := by
  have hχ : ContDiff ℝ ∞ (⇑bump : ℝ → ℝ) := bump_contDiff
  have hχs : tsupport (⇑bump : ℝ → ℝ) ⊆ Set.Icc (1 / 2 : ℝ) 2 := bump_tsupport
  -- (a) ambient integration by parts for the two cone lifts
  have hibp := Input2PrincipalIBP481.principal_sum_ibp
    (fun x : Euc3 => (((⇑bump : ℝ → ℝ) ‖x‖ : ℝ) : ℂ) • f (‖x‖⁻¹ • x))
    (fun x : Euc3 => (((⇑bump : ℝ → ℝ) ‖x‖ : ℝ) : ℂ) • g (‖x‖⁻¹ • x))
    ((Input2ConeLift483.cone_lift_contDiff f hf _ hχ hχs).of_le (by simp))
    ((Input2ConeLift483.cone_lift_contDiff g hg _ hχ hχs).of_le (by simp))
    (Input2ConeLift483.cone_lift_hasCompactSupport f _ hχs)
    (Input2ConeLift483.cone_lift_hasCompactSupport g _ hχs)
  obtain ⟨hi1, hi2⟩ := Input2ConePairing485.cone_pairings_integrable f g hf hg _ hχ hχs
  have hΦ0 := (integral_sub hi1 hi2).trans (sub_eq_zero.mpr hibp)
  -- (b) polar factorization onto the upper hemisphere
  have hpolar := Input2ConePolar483.cone_polar_factor
    (fun x : Euc3 =>
      ⟪∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
          (fderiv ℝ (fun y : Euc3 => (((⇑bump : ℝ → ℝ) ‖y‖ : ℝ) : ℂ) • f (‖y‖⁻¹ • y)) x
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))),
        (((⇑bump : ℝ → ℝ) ‖x‖ : ℝ) : ℂ) • g (‖x‖⁻¹ • x)⟫_ℂ -
      ⟪(((⇑bump : ℝ → ℝ) ‖x‖ : ℝ) : ℂ) • f (‖x‖⁻¹ • x),
        ∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
          (fderiv ℝ (fun y : Euc3 => (((⇑bump : ℝ → ℝ) ‖y‖ : ℝ) : ℂ) • g (‖y‖⁻¹ • y)) x
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))⟫_ℂ)
    (⇑bump : ℝ → ℝ)
    (fun w : Sphere3 =>
      ⟪∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => (w : Euc3) i) j
          (fderiv ℝ f (w : Euc3) ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))),
        g (w : Euc3)⟫_ℂ -
      ⟪f (w : Euc3), ∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC
          (fun i => (w : Euc3) i) j
          (fderiv ℝ g (w : Euc3) ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))⟫_ℂ)
    (fun w R hR => Input2ConePairing485.cone_pairing_rep f g hf hg _ hχ w R hR)
    (fun w hw => Input2ConePairing485.sphere_pairing_diff_zero_off f g hKf hKg w hw)
  have hpolar0 := hΦ0.symm.trans hpolar
  -- (c) the radial factor is positive, so the sphere integral vanishes
  have hI := Input2ConePolar483.radial_factor_pos (⇑bump : ℝ → ℝ) hχ.continuous
    bump.hasCompactSupport 1 one_pos bump_one
  have hIne : (((∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ((⇑bump : ℝ → ℝ) r) ^ 2 : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hI.ne'
  have hΔ := (mul_eq_zero.mp hpolar0.symm).resolve_right hIne
  -- (d) split the sphere integral: both pairings are continuous on a compact space,
  -- and the restricted spherical measure is finite
  have c1 : Continuous (fun n : Sphere3 =>
      ⟪∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ f (n : Euc3) ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))),
        g (n : Euc3)⟫_ℂ) :=
    ((Input2ConePairing485.continuous_tangential_sum f hf).comp continuous_subtype_val).inner
      (hg.continuous.comp continuous_subtype_val)
  have c2 : Continuous (fun n : Sphere3 =>
      ⟪f (n : Euc3), ∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC
          (fun i => (n : Euc3) i) j
          (fderiv ℝ g (n : Euc3) ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))⟫_ℂ) :=
    (hf.continuous.comp continuous_subtype_val).inner
      ((Input2ConePairing485.continuous_tangential_sum g hg).comp continuous_subtype_val)
  have j1 := c1.integrable_of_hasCompactSupport (μ := (volume : Measure Euc3).toSphere.restrict
    {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) (HasCompactSupport.of_compactSpace _)
  have j2 := c2.integrable_of_hasCompactSupport (μ := (volume : Measure Euc3).toSphere.restrict
    {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) (HasCompactSupport.of_compactSpace _)
  exact sub_eq_zero.mp ((integral_sub j1 j2).symm.trans hΔ)

end Input2PrincipalSymmetric485
