import Input2ActualAngularPrincipal268

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946
open scoped InnerProductSpace BigOperators

namespace Input2TangentialSkew481
open Input2ActualAngularPrincipal268 Input2ActualRadialClifford268

theorem tangentialC_skew (n : Fin 3 → ℝ) (j : Fin 3) (z w : CValue) :
    ⟪Input2ActualAngularPrincipal268.tangentialC n j z, w⟫_ℂ =
      -⟪z, Input2ActualAngularPrincipal268.tangentialC n j w⟫_ℂ := by
  have ha : KWPairPrincipal314.principal j (radialGamma n w) + (n j : ℂ) • w =
      tangentialC n j w := by
    have h := principal_radialGamma_anticomm n j w
    apply PiLp.ext
    intro a
    have h' := congrArg (fun v : CValue => v a) h
    simp only [tangentialC, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul] at h' ⊢
    linear_combination h'
  conv_rhs => rw [← ha]
  simp only [tangentialC, inner_sub_left, inner_neg_left, inner_smul_left,
    Complex.conj_ofReal, radialGamma_skew, neg_neg,
    KWPairPrincipal314.principal_skew, inner_add_right, inner_smul_right]
  ring

noncomputable def coefficientCLM (j : Fin 3) (z : CValue) : Euc3 →L[ℝ] CValue :=
  -(∑ k : Fin 3, (EuclideanSpace.proj k).smulRight
      (KWPairPrincipal314.principal k (KWPairPrincipal314.principal j z))) -
    (EuclideanSpace.proj j).smulRight z

theorem coefficientCLM_apply (j : Fin 3) (z : CValue) (y : Euc3) :
    coefficientCLM j z y = tangentialC (fun i => y i) j z := by
  simp [coefficientCLM, tangentialC, radialGamma, Complex.coe_smul]

theorem coefficient_fderiv (j : Fin 3) (z : CValue) (x v : Euc3) :
    fderiv ℝ (fun y : Euc3 => tangentialC (fun i => y i) j z) x v =
      tangentialC (fun i => v i) j z := by
  have he : (fun y : Euc3 => tangentialC (fun i => y i) j z) = coefficientCLM j z := by
    funext y
    exact (coefficientCLM_apply j z y).symm
  rw [he, ContinuousLinearMap.fderiv, coefficientCLM_apply]

theorem tangentialC_single_self (j : Fin 3) (z : CValue) :
    tangentialC (Pi.single j 1) j z = 0 := by
  classical
  simp [tangentialC, radialGamma, Pi.single_apply, principal_sq]

theorem tangentialC_axis_deriv_zero (j : Fin 3) (z : CValue) (x : Euc3) :
    fderiv ℝ (fun y : Euc3 => Input2ActualAngularPrincipal268.tangentialC (fun i => y i) j z) x
      ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)) = 0 := by
  rw [coefficient_fderiv]
  exact tangentialC_single_self j z

end Input2TangentialSkew481
