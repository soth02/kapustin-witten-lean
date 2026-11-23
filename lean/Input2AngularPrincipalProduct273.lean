import Input2ActualAngularPrincipal268
import Input2MovingGamma270
set_option autoImplicit false
open KWSzaHtail258 KWSeamm280 Input2PolarTensorCore946
open scoped BigOperators
namespace Input2AngularPrincipalProduct273

/-- At a positive-radius polar point the moving Clifford map is the literal
`radialGamma` of the sphere point. -/
theorem radialGamma_direction_polar (c R : ℝ) (hR : 0 < R) (omega : Sphere3) (v : CValue) :
    Input2ActualRadialClifford268.radialGamma
        (fun k => direction c (polarMap c (R, omega)) k) v =
      Input2ActualRadialClifford268.radialGamma (omega : Euc3) v := by
  rw [Input2MovingGamma270.radialGamma_polar c R hR omega v]
  rfl

theorem angular_principal_gamma_product
    (c R : ℝ) (hR : 0 < R) (omega : Sphere3)
    (f : X3 → CValue)
    (hf : DifferentiableAt ℝ f (polarMap c (R, omega))) :
    let x : X3 := polarMap c (R, omega)
    let n : Euc3 := (omega : Euc3)
    let Gamma : X3 → CValue → CValue := fun y z =>
      Input2ActualRadialClifford268.radialGamma
        (fun k => direction c y k) z
    let L : (X3 → CValue) → CValue := fun h =>
      ∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC n j
          (fderiv ℝ h x (Pi.single j 1))
    L (fun y => Gamma y (f y)) + Gamma x (L f) =
      ((2 : ℂ) * ((R⁻¹ : ℝ) : ℂ)) • Gamma x (f x) := by
  dsimp only
  have hD : ∀ j : Fin 3,
      fderiv ℝ (fun y => Input2ActualRadialClifford268.radialGamma
          (fun k => direction c y k) (f y)) (polarMap c (R, omega)) (Pi.single j 1) =
        ((R⁻¹ : ℝ) : ℂ) •
            (KWPairPrincipal314.principal j (f (polarMap c (R, omega))) -
              ((omega : Euc3) j : ℂ) •
                Input2ActualRadialClifford268.radialGamma (omega : Euc3)
                  (f (polarMap c (R, omega)))) +
          Input2ActualRadialClifford268.radialGamma (omega : Euc3)
            (fderiv ℝ f (polarMap c (R, omega)) (Pi.single j 1)) := by
    intro j
    rw [← radialGamma_direction_polar c R hR omega,
      ← radialGamma_direction_polar c R hR omega]
    exact Input2MovingGamma270.moving_gamma_product_coordinate c R hR omega f hf j
  rw [radialGamma_direction_polar c R hR omega, radialGamma_direction_polar c R hR omega]
  simp only [hD, Input2ActualAngularPrincipal268.tangentialC_add,
    Input2ActualAngularPrincipal268.tangentialC_smul,
    Input2ActualAngularPrincipal268.tangential_anticomm_radialGamma omega]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum,
    Input2ActualAngularPrincipal268.tangential_two_gamma_contraction omega,
    Finset.sum_neg_distrib, ← Input2ActualAngularPrincipal268.radialGamma_sum,
    add_assoc, neg_add_cancel, add_zero, smul_smul, mul_comm]

end Input2AngularPrincipalProduct273
