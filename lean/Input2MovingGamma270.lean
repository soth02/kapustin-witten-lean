import Input2ActualRadialClifford268
import Input2PolarTensorDerivative957
set_option autoImplicit false
open KWSzaHtail258 KWSeamm280 Input2PolarTensorCore946
open scoped BigOperators
namespace Input2MovingGamma270

/-- The actual principal `KWPairPrincipal314.principal j` as a complex-linear map,
from the accepted additivity and complex homogeneity (accepted362). -/
noncomputable def principalLinear (j : Fin 3) : CValue →ₗ[ℂ] CValue where
  toFun := KWPairPrincipal314.principal j
  map_add' := KWLeibSmul359.principal_add j
  map_smul' := KWLeibSmul359.principal_smul j

/-- Its real continuous-linear realization on the finite-dimensional fibre. -/
noncomputable def principalCLM (j : Fin 3) : CValue →L[ℝ] CValue :=
  (LinearMap.toContinuousLinearMap (principalLinear j)).restrictScalars ℝ

theorem principalCLM_apply (j : Fin 3) (z : CValue) :
    principalCLM j z = KWPairPrincipal314.principal j z := rfl

theorem hasFDerivAt_principal_comp (j : Fin 3) {f : X3 → CValue} {x : X3}
    (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (fun y => KWPairPrincipal314.principal j (f y))
      ((principalCLM j).comp (fderiv ℝ f x)) x :=
  (principalCLM j).hasFDerivAt.comp x hf.hasFDerivAt

/-- The complexified `k`-th direction coordinate. -/
noncomputable def dirCoordC (c : ℝ) (k : Fin 3) (y : X3) : ℂ :=
  ((direction c y k : ℝ) : ℂ)

/-- Its real Frechet derivative, transported from accepted957 `directionFDeriv`. -/
noncomputable def dirCoordCFDeriv (c : ℝ) (x : X3) (k : Fin 3) : X3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((EuclideanSpace.proj k).comp
    (Input2PolarTensorDerivative957.directionFDeriv c x))

theorem hasFDerivAt_dirCoordC {c : ℝ} {x : X3} (hx : x ≠ center c) (k : Fin 3) :
    HasFDerivAt (dirCoordC c k) (dirCoordCFDeriv c x k) x := by
  have h1 : HasFDerivAt (fun y => direction c y k)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).comp
        (Input2PolarTensorDerivative957.directionFDeriv c x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).hasFDerivAt.comp x
      (Input2PolarTensorDerivative957.hasFDerivAt_direction_of_ne_center hx)
  exact Complex.ofRealCLM.hasFDerivAt.comp x h1

theorem dirCoordC_polar (c R : ℝ) (hR : 0 < R) (omega : Sphere3) (k : Fin 3) :
    dirCoordC c k (polarMap c (R, omega)) = (((omega : Euc3) k : ℝ) : ℂ) := by
  unfold dirCoordC
  rw [Input2PolarTensorDerivative957.direction_polarMap c R hR omega]

theorem dirCoordCFDeriv_polar (c R : ℝ) (hR : 0 < R) (omega : Sphere3) (j k : Fin 3) :
    dirCoordCFDeriv c (polarMap c (R, omega)) k (Pi.single j 1) =
      ((R⁻¹ * ((Pi.single j 1 : X3) k - (omega : Euc3) j * (omega : Euc3) k) : ℝ) : ℂ) := by
  unfold dirCoordCFDeriv
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Input2PolarTensorDerivative957.directionFDeriv_polarMap_apply_single c R hR omega j]
  rfl

theorem radialGamma_polar (c R : ℝ) (hR : 0 < R) (omega : Sphere3) (v : CValue) :
    Input2ActualRadialClifford268.radialGamma
        (fun k => direction c (polarMap c (R, omega)) k) v =
      ∑ k : Fin 3, (((omega : Euc3) k : ℝ) : ℂ) • KWPairPrincipal314.principal k v := by
  unfold Input2ActualRadialClifford268.radialGamma
  rw [Input2PolarTensorDerivative957.direction_polarMap c R hR omega]

/-- The finite coefficient-derivative sum: `sum_k R^-1 (delta_jk - w_j w_k) P_k`. -/
theorem coeff_sum (R : ℝ) (w : Euc3) (j : Fin 3) (P : Fin 3 → CValue) :
    ∑ k : Fin 3, ((R⁻¹ * ((Pi.single j 1 : X3) k - w j * w k) : ℝ) : ℂ) • P k =
      ((R⁻¹ : ℝ) : ℂ) • (P j - (w j : ℂ) • ∑ k : Fin 3, (w k : ℂ) • P k) := by
  have h1 : ∀ k : Fin 3, ((R⁻¹ * ((Pi.single j 1 : X3) k - w j * w k) : ℝ) : ℂ) • P k =
      ((R⁻¹ : ℝ) : ℂ) • ((((Pi.single j 1 : X3) k : ℝ) : ℂ) • P k -
        (w j : ℂ) • ((w k : ℂ) • P k)) := by
    intro k
    rw [smul_sub, smul_smul, smul_smul, smul_smul, ← sub_smul]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun k _ => h1 k), ← Finset.smul_sum, Finset.sum_sub_distrib,
    ← Finset.smul_sum]
  congr 2
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp

theorem moving_gamma_product_coordinate
    (c R : ℝ) (hR : 0 < R) (omega : Sphere3)
    (f : X3 → CValue)
    (hf : DifferentiableAt ℝ f (polarMap c (R, omega))) (j : Fin 3) :
    let x : X3 := polarMap c (R, omega)
    let n : Euc3 := (omega : Euc3)
    let Gamma : X3 → CValue → CValue := fun y z =>
      Input2ActualRadialClifford268.radialGamma
        (fun k => direction c y k) z
    fderiv ℝ (fun y => Gamma y (f y)) x (Pi.single j 1) =
      ((R⁻¹ : ℝ) : ℂ) •
        (KWPairPrincipal314.principal j (f x) -
          (n j : ℂ) • Gamma x (f x)) +
        Gamma x (fderiv ℝ f x (Pi.single j 1)) := by
  dsimp only
  have hx : polarMap c (R, omega) ≠ center c :=
    Input2PolarTensorDerivative957.polarMap_ne_center c R hR omega
  have hD : HasFDerivAt
      (fun y => Input2ActualRadialClifford268.radialGamma (fun k => direction c y k) (f y))
      (∑ k : Fin 3,
        (dirCoordC c k (polarMap c (R, omega)) •
            (principalCLM k).comp (fderiv ℝ f (polarMap c (R, omega))) +
          (dirCoordCFDeriv c (polarMap c (R, omega)) k).smulRight
            (KWPairPrincipal314.principal k (f (polarMap c (R, omega))))))
      (polarMap c (R, omega)) :=
    HasFDerivAt.sum (u := Finset.univ)
      (fun k _ => (hasFDerivAt_dirCoordC hx k).smul (hasFDerivAt_principal_comp k hf))
  rw [hD.fderiv, radialGamma_polar c R hR omega, radialGamma_polar c R hR omega]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, principalCLM_apply,
    dirCoordC_polar c R hR omega, dirCoordCFDeriv_polar c R hR omega j]
  rw [Finset.sum_add_distrib, coeff_sum, add_comm]

end Input2MovingGamma270
