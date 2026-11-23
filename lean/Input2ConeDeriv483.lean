import Input2ActualAngularPrincipal268
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv

set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946
open scoped InnerProductSpace
namespace Input2ConeDeriv483

theorem cone_lift_fderiv (f : Euc3 → CValue) (hf : Differentiable ℝ f)
    (χ : ℝ → ℝ) (hχ : Differentiable ℝ χ) (ω : Sphere3) (R : ℝ) (hR : 0 < R) (v : Euc3) :
    fderiv ℝ (fun x : Euc3 => ((χ ‖x‖ : ℝ) : ℂ) • f (‖x‖⁻¹ • x)) (R • (ω : Euc3)) v =
      ((deriv χ R * ⟪(ω : Euc3), v⟫_ℝ : ℝ) : ℂ) • f (ω : Euc3) +
        ((χ R * R⁻¹ : ℝ) : ℂ) • fderiv ℝ f (ω : Euc3) (v - ⟪(ω : Euc3), v⟫_ℝ • (ω : Euc3)) := by
  have hw : ‖(ω : Euc3)‖ = 1 := by simpa using ω.property
  have hn : ‖R • (ω : Euc3)‖ = R := by simp [norm_smul, hw, abs_of_pos hR]
  have hx : R • (ω : Euc3) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact (ne_of_gt hR) hn.symm
  have hN := (differentiableAt_id.norm ℝ hx).hasFDerivAt
  have hEval : ∀ w : Euc3, fderiv ℝ (fun x : Euc3 => ‖x‖) (R • (ω : Euc3)) w =
      ⟪(ω : Euc3), w⟫_ℝ := by
    intro w
    have hS := hN.norm_sq
    simp only [id_eq, norm_norm] at hS
    have hh := congrArg (fun L : Euc3 →L[ℝ] ℝ => L w)
      (hS.fderiv.symm.trans (hasStrictFDerivAt_norm_sq (R • (ω : Euc3))).hasFDerivAt.fderiv)
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply, smul_eq_mul, hn, inner_smul_left, RCLike.conj_to_real] at hh
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, two_smul] at hh
    apply mul_left_cancel₀ (ne_of_gt hR)
    nlinarith only [hh]
  have hnormalize : ‖R • (ω : Euc3)‖⁻¹ • (R • (ω : Euc3)) = (ω : Euc3) := by
    rw [hn, smul_smul, inv_mul_cancel₀ (ne_of_gt hR), one_smul]
  have hi := (hasDerivAt_inv (by simpa [hn] using ne_of_gt hR)).hasFDerivAt.comp
    (R • (ω : Euc3)) hN
  have hnormed := hi.smul (hasFDerivAt_id (R • (ω : Euc3)))
  have hfc := (hf (‖R • (ω : Euc3)‖⁻¹ • (R • (ω : Euc3)))).hasFDerivAt
  have hcomp := hfc.comp (f := fun y : Euc3 => ‖y‖⁻¹ • y) (R • (ω : Euc3)) hnormed
  have hc := (hχ R).hasDerivAt.hasFDerivAt
  rw [← hn] at hc
  have hprod := (hc.comp (f := fun y : Euc3 => ‖y‖) (R • (ω : Euc3)) hN).smul hcomp
  have heq := congrArg (fun L : Euc3 →L[ℝ] CValue => L v) hprod.fderiv
  dsimp only [Function.comp_def, id_eq] at heq
  change fderiv ℝ (fun x : Euc3 => χ ‖x‖ • f (‖x‖⁻¹ • x)) (R • (ω : Euc3)) v = _
  rw [heq]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.id_apply, hn, hnormalize, hEval,
    smul_eq_mul]
  have hv : R⁻¹ • v + (⟪(ω : Euc3), v⟫_ℝ * -(R ^ 2)⁻¹) • (R • (ω : Euc3)) =
      R⁻¹ • (v - ⟪(ω : Euc3), v⟫_ℝ • (ω : Euc3)) := by
    simp only [smul_sub, smul_smul]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 1
    congr 1
    field_simp
    <;> ring
  rw [hv, map_smul]
  simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt hR), one_smul]
  rw [mul_comm ⟪(ω : Euc3), v⟫_ℝ (deriv χ R), add_comm]
  rfl

end Input2ConeDeriv483
