import Input2AngularFullActionLinearity336

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946
open scoped BigOperators

namespace Input2MeridianAction450

theorem meridian_action (S : Euc3 → ℝ) (G : Euc3 → CValue) (φ χ : CValue) (x : Euc3)
    (hx1 : x 1 = 0)
    (hSd : DifferentiableAt ℝ S x) (hGd : DifferentiableAt ℝ G x)
    (hS0 : fderiv ℝ S x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (0 : Fin 3) (1 : ℝ))) = 0)
    (hS1 : fderiv ℝ S x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (1 : Fin 3) (1 : ℝ))) = 0)
    (hGx : G x = φ)
    (hG0 : fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (0 : Fin 3) (1 : ℝ))) = 0)
    (hG2 : fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (2 : Fin 3) (1 : ℝ))) = 0)
    (hG1 : fderiv ℝ G x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (1 : Fin 3) (1 : ℝ))) =
      (((x 0)⁻¹ : ℝ) : ℂ) • χ) :
    (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
          (fderiv ℝ (fun y : Euc3 => S y • G y) x
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => x j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => x j)
          ((x 2)⁻¹ + x 2) ((x 2)⁻¹) (x 0) (x 1) (S x • G x)) - S x • G x =
    fderiv ℝ S x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (2 : Fin 3) (1 : ℝ))) •
        (-(((x 0 : ℝ) : ℂ) • KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 φ))) +
      S x • (-((((x 0)⁻¹ : ℝ) : ℂ) •
            (((x 0 : ℝ) : ℂ) • KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1 χ) +
              ((x 2 : ℝ) : ℂ) • KWPairPrincipal314.principal 2 (KWPairPrincipal314.principal 1 χ))) -
          Input2ActualRadialClifford268.radialGamma (fun j => x j)
            (Input2ChargeOnePotentialClifford269.complexPot (fun j => x j)
              ((x 2)⁻¹ + x 2) ((x 2)⁻¹) (x 0) (x 1) φ) - φ) := by
  have hd := fderiv_smul hSd hGd
  have w0 : fderiv ℝ (fun y => S y • G y) x
      ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (0 : Fin 3) 1)) = 0 := by
    simp only [hd, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, hG0, hS0, smul_zero, zero_smul, add_zero]
  have w1 : fderiv ℝ (fun y => S y • G y) x
      ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (1 : Fin 3) 1)) =
      S x • ((((x 0)⁻¹ : ℝ) : ℂ) • χ) := by
    simp only [hd, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, hG1, hS1, zero_smul, add_zero]
  have w2 : fderiv ℝ (fun y => S y • G y) x
      ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (2 : Fin 3) 1)) =
      fderiv ℝ S x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single (2 : Fin 3) 1)) • φ := by
    simp only [hd, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, hG2, hGx, smul_zero, zero_add]
  rw [Fin.sum_univ_three, w0, w1, w2, hGx]
  simp only [← Complex.coe_smul]
  simp only [Input2ActualAngularPrincipal268.tangentialC,
    Input2ActualRadialClifford268.radialGamma, Fin.sum_univ_three,
    KWLeibSmul359.principal_smul, KWPrincipalIBP345.principal_zero,
    Input2ActualAngularPrincipal268.principal_sq, hx1, Complex.ofReal_zero,
    smul_zero, zero_smul, add_zero, zero_add, smul_neg, sub_zero, neg_zero]
  rw [Input2AngularFullActionLinearity336.complexPot_smul]
  simp only [KWLeibSmul359.principal_smul, smul_add, smul_sub, smul_neg,
    smul_comm (x 0 : ℂ) (S x : ℂ), smul_comm (x 2 : ℂ) (S x : ℂ)]
  module


end Input2MeridianAction450
