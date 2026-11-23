import Input2PolarTensorDerivative957
import Input2ActualAngularPrincipal268
set_option autoImplicit false
open KWSzaHtail258 KWSeamm280 Input2PolarTensorCore946
open scoped BigOperators
namespace Input2AngularRadialPullback279

/-- Real scalars act on `CValue` as their complex casts. -/
theorem real_smul_eq_coe_smul (r : ℝ) (v : CValue) : r • v = (r : ℂ) • v :=
  (Complex.coe_smul r v).symm

/-- One coordinate of the pulled-back contraction: the chain rule through the accepted
direction derivative, then real scalars passed through `tangentialC`. -/
theorem tangentialC_pullback_single (c R : ℝ) (hR : 0 < R) (omega : Sphere3)
    (L : Euc3 →L[ℝ] CValue) (j : Fin 3) :
    Input2ActualAngularPrincipal268.tangentialC (omega : Euc3) j
        ((L.comp (Input2PolarTensorDerivative957.directionFDeriv c (polarMap c (R, omega))))
          (Pi.single j 1)) =
      ((R⁻¹ : ℝ) : ℂ) •
        (Input2ActualAngularPrincipal268.tangentialC (omega : Euc3) j
            (L ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))) -
          (((omega : Euc3) j : ℝ) : ℂ) •
            Input2ActualAngularPrincipal268.tangentialC (omega : Euc3) j (L (omega : Euc3))) := by
  rw [ContinuousLinearMap.comp_apply,
    Input2PolarTensorDerivative957.directionFDeriv_polarMap_apply_single c R hR omega j,
    L.map_smul, L.map_sub, L.map_smul, real_smul_eq_coe_smul, real_smul_eq_coe_smul,
    Input2ActualAngularPrincipal268.tangentialC_smul,
    Input2ActualAngularPrincipal268.tangentialC_sub,
    Input2ActualAngularPrincipal268.tangentialC_smul]

theorem angular_principal_radial_pullback
    (c R : ℝ) (hR : 0 < R) (omega : Sphere3)
    (f : Euc3 → CValue)
    (hf : DifferentiableAt ℝ f (omega : Euc3)) :
    let x : X3 := polarMap c (R, omega)
    let n : Euc3 := (omega : Euc3)
    let F : X3 → CValue := fun y => f (direction c y)
    DifferentiableAt ℝ F x ∧
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC n j
          (fderiv ℝ F x (Pi.single j 1))) =
        ((R⁻¹ : ℝ) : ℂ) •
          (∑ j : Fin 3,
            Input2ActualAngularPrincipal268.tangentialC n j
              (fderiv ℝ f n
                ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
                  (Pi.single j 1)))) := by
  intro x n F
  have hx : x ≠ center c := Input2PolarTensorDerivative957.polarMap_ne_center c R hR omega
  have hdir : direction c x = n := Input2PolarTensorDerivative957.direction_polarMap c R hR omega
  have hf' : HasFDerivAt f (fderiv ℝ f n) (direction c x) := by
    rw [hdir]
    exact hf.hasFDerivAt
  have hF : HasFDerivAt F
      ((fderiv ℝ f n).comp (Input2PolarTensorDerivative957.directionFDeriv c x)) x :=
    hf'.comp x (Input2PolarTensorDerivative957.hasFDerivAt_direction_of_ne_center hx)
  refine ⟨hF.differentiableAt, ?_⟩
  rw [hF.fderiv]
  rw [Finset.sum_congr rfl (fun j _ =>
    tangentialC_pullback_single c R hR omega (fderiv ℝ f n) j)]
  rw [← Finset.smul_sum, Finset.sum_sub_distrib,
    Input2ActualAngularPrincipal268.tangential_sum_zero omega (fderiv ℝ f n n), sub_zero]

end Input2AngularRadialPullback279
