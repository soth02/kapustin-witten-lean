import Input2ConeDeriv483

set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946
open Input2ActualAngularPrincipal268
open scoped BigOperators InnerProductSpace
namespace Input2ConeSum483

theorem tangentialC_homogeneous (R : ℝ) (n : Fin 3 → ℝ) (j : Fin 3) (z : CValue) :
    tangentialC (fun i => R * n i) j z = (R : ℂ) • tangentialC n j z := by
  unfold tangentialC Input2ActualRadialClifford268.radialGamma
  simp only [Complex.ofReal_mul, mul_smul, Finset.smul_sum, smul_sub, smul_neg]

theorem cone_lift_principal_sum (f : Euc3 → CValue) (hf : Differentiable ℝ f)
    (χ : ℝ → ℝ) (hχ : Differentiable ℝ χ) (ω : Sphere3) (R : ℝ) (hR : 0 < R) :
    (∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => (R • (ω : Euc3)) i) j
      (fderiv ℝ (fun x : Euc3 => ((χ ‖x‖ : ℝ) : ℂ) • f (‖x‖⁻¹ • x)) (R • (ω : Euc3))
        ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) =
      ((χ R : ℝ) : ℂ) • ∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC
        (fun i => (ω : Euc3) i) j
        (fderiv ℝ f (ω : Euc3) ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))) := by
  have hj (j : Fin 3) : ⟪(ω : Euc3),
      ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))⟫_ℝ = (ω : Euc3) j := by
    change ⟪(ω : Euc3), EuclideanSpace.single j 1⟫_ℝ = _
    simp [EuclideanSpace.inner_single_right]
  simp_rw [Input2ConeDeriv483.cone_lift_fderiv f hf χ hχ ω R hR, hj]
  have hr : (R : ℂ) * ((χ R * R⁻¹ : ℝ) : ℂ) = (χ R : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  change (∑ j : Fin 3, tangentialC (fun i => R * (ω : Euc3) i) j _) = _
  simp_rw [tangentialC_homogeneous, tangentialC_add, tangentialC_smul,
    map_sub, map_smul]
  simp only [← Complex.coe_smul, tangentialC_sub, tangentialC_smul,
    smul_add, smul_sub, smul_smul, hr, Complex.ofReal_mul]
  have ha (j : Fin 3) : (R : ℂ) * (((deriv χ R : ℝ) : ℂ) * ((ω : Euc3) j : ℂ)) =
      ((R : ℂ) * ((deriv χ R : ℝ) : ℂ)) * ((ω : Euc3) j : ℂ) := by ring
  simp_rw [ha, mul_smul]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [← Finset.smul_sum]
  rw [tangential_sum_zero ω (f (ω : Euc3))]
  have hz := tangential_sum_zero ω (fderiv ℝ f (ω : Euc3) (ω : Euc3))
  rw [hz]
  simp only [smul_zero, zero_add, sub_zero, smul_smul]
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  have hc : (R : ℂ) * ((χ R : ℝ) : ℂ) * (R : ℂ)⁻¹ = (χ R : ℂ) := by
    field_simp [hRc]
  simpa only [Complex.ofReal_inv, ← mul_assoc, hc]

end Input2ConeSum483
