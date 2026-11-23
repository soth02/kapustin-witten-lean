import Input2MeridianAb443
import Input2ComplexPotDecomp458
import EquatorAlgebra468

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946

namespace Input2EquatorRemainderPt481

theorem principal_real_smul (j : Fin 3) (c : ℝ) (v : CValue) :
    KWPairPrincipal314.principal j (c • v) = c • KWPairPrincipal314.principal j v := by
  exact (Input2MovingGamma270.principalCLM j).map_smul c v
theorem equator_remainder_pointwise (gc : CValue → CValue)
    (hgadd : ∀ z w : CValue, gc (z + w) = gc z + gc w)
    (hgsmul : ∀ (c : ℂ) (z : CValue), gc (c • z) = c • gc z)
    (κ μ : ℂ)
    (B : ℝ → CValue →L[ℝ] CValue)
    (hBform : ∀ (b : ℝ) (φ : CValue), B b φ =
        -((((Real.sqrt (1 - b ^ 2))⁻¹ : ℝ) : ℂ) •
            (((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) • KWPairPrincipal314.principal 0
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)) +
              ((b : ℝ) : ℂ) • KWPairPrincipal314.principal 2
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)))) -
          Input2ActualRadialClifford268.radialGamma
            (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
            (Input2ChargeOnePotentialClifford269.complexPot
              (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
              (b⁻¹ + b) (b⁻¹) (Real.sqrt (1 - b ^ 2)) 0 φ) - φ)
    (α0 : CValue →L[ℝ] CValue)
    (hα0 : ∀ z : CValue, α0 z =
      Input2ActualRadialClifford268.radialGamma (![0, 0, 1] : Fin 3 → ℝ)
        (Input2ChargeOnePotentialClifford269.complexPot (![0, 0, 0] : Fin 3 → ℝ) 1 1 1 0 z))
    (R : ℝ → CValue →L[ℝ] CValue)
    (hRform : ∀ (b : ℝ) (z : CValue), R b z =
      (Real.sqrt (1 - b ^ 2))⁻¹ • Input2MeridianAb443.T (μ • z - B b z) - (1 / b) • α0 z)
    (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (z : CValue) :
    R b z =
      (Real.sqrt (1 - b ^ 2))⁻¹ • Input2MeridianAb443.T (μ • z) +
      (Real.sqrt (1 - b ^ 2))⁻¹ • Input2MeridianAb443.T (KWPairPrincipal314.principal 0
        (KWPairPrincipal314.principal 1 (gc z - κ • z))) +
      (b * (Real.sqrt (1 - b ^ 2))⁻¹ ^ 2) • Input2MeridianAb443.T (KWPairPrincipal314.principal 2
        (KWPairPrincipal314.principal 1 (gc z - κ • z))) +
      Real.sqrt (1 - b ^ 2) • Input2MeridianAb443.T (KWPairPrincipal314.principal 0
        (Input2ChargeOnePotentialClifford269.complexPot (![1, 0, 0] : Fin 3 → ℝ) 0 0 0 0 z)) +
      b • Input2MeridianAb443.T (KWPairPrincipal314.principal 0
        (Input2ChargeOnePotentialClifford269.complexPot (![0, 0, 0] : Fin 3 → ℝ) 1 0 0 0 z)) +
      b • Input2MeridianAb443.T (KWPairPrincipal314.principal 2
        (Input2ChargeOnePotentialClifford269.complexPot (![1, 0, 0] : Fin 3 → ℝ) 0 0 0 0 z)) +
      (b ^ 2 * (Real.sqrt (1 - b ^ 2))⁻¹) • Input2MeridianAb443.T (KWPairPrincipal314.principal 2
        (Input2ChargeOnePotentialClifford269.complexPot (![0, 0, 0] : Fin 3 → ℝ) 1 0 0 0 z)) +
      (Real.sqrt (1 - b ^ 2))⁻¹ • Input2MeridianAb443.T z +
      (-b / (1 + Real.sqrt (1 - b ^ 2))) • Input2MeridianAb443.T (KWPairPrincipal314.principal 0
        (Input2ChargeOnePotentialClifford269.complexPot (![0, 0, 0] : Fin 3 → ℝ) 0 1 1 0 z)) +
      (Real.sqrt (1 - b ^ 2))⁻¹ • Input2MeridianAb443.T (KWPairPrincipal314.principal 2
        (Input2ChargeOnePotentialClifford269.complexPot (![0, 0, 0] : Fin 3 → ℝ) 1 0 0 0 z)) +
      Input2MeridianAb443.T (KWPairPrincipal314.principal 2
        (Input2ChargeOnePotentialClifford269.complexPot (![0, 0, 0] : Fin 3 → ℝ) 0 1 1 0 z)) := by
  have hb0 : b ≠ 0 := hb.1.ne'
  have hp : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  have hr0 : Real.sqrt (1 - b ^ 2) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hd : 1 + Real.sqrt (1 - b ^ 2) ≠ 0 := by positivity
  have hsq := Real.sq_sqrt (le_of_lt hp)
  rw [hRform, hBform, hα0, Input2EquatorRemainder468.leading_formula,
    Input2ComplexPotDecomp458.complexPot_param_decomposition]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Complex.ofReal_zero, zero_smul, add_zero, mul_zero,
    Input2EquatorRemainder468.radial_meridian]
  simp only [KWLeibSmul359.principal_add, KWLeibSmul359.principal_smul,
    Complex.coe_smul, principal_real_smul, map_add, map_sub, map_neg, map_smul,
    smul_add, smul_sub, smul_smul]
  match_scalars <;> field_simp [hb0, hr0, hd] <;> nlinarith

end Input2EquatorRemainderPt481
