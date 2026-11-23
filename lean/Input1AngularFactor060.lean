import RadialDefinitions718
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
namespace Input1AngularFactor060
open scoped RealInnerProductSpace

/-- Step (3)/(4) helper: the 717 diagonal adjoint action is linear in its
vector argument (proved inline from 717 :154-176, as the frozen route says). -/
theorem diagonalAd_smul (b : Space) (c : ℝ) (v : V) :
    diagonalAd b (c • v) = c • diagonalAd b v := by
  ext ⟨r, j⟩
  fin_cases j <;> simp [diagonalAd, taubesBracket] <;> ring

/-- Step (3): the projected tangent vectors of 718 :50 are orthogonal to q. -/
theorem inner_radialTangent (q : Space) (hq : q ≠ 0) (i : Fin 3) :
    ⟪q, radialTangent q i⟫ = 0 := by
  have hn : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  simp only [radialTangent, sigma, inner_sub_right, inner_smul_right,
    EuclideanSpace.inner_single_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real, one_mul]
  rw [div_mul_cancel₀ _ hn, sub_self]

/-- The weight written through ‖x‖² (no norm derivative is in the pin). -/
theorem weight_eq (lambda : ℝ) (x : Space) :
    ‖x‖ ^ (-lambda) = (‖x‖ ^ 2) ^ (-lambda / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]
  congr 1
  push_cast
  ring

/-- Steps (1),(3): the weight has a derivative at q ≠ 0 which kills every
projected tangent direction radialTangent q i. -/
theorem weight_hasFDerivAt (lambda : ℝ) (q : Space) (hq : q ≠ 0) :
    HasFDerivAt (fun x : Space => ‖x‖ ^ (-lambda))
      (((-lambda / 2) * (‖q‖ ^ 2) ^ (-lambda / 2 - 1)) • (2 • innerSL ℝ q)) q := by
  have hne : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  have hsq : HasFDerivAt (fun x : Space => ‖x‖ ^ 2) (2 • innerSL ℝ q) q :=
    (hasStrictFDerivAt_norm_sq q).hasFDerivAt
  have hfun : (fun x : Space => ‖x‖ ^ (-lambda)) = fun x => (‖x‖ ^ 2) ^ (-lambda / 2) :=
    funext (weight_eq lambda)
  rw [hfun]
  exact hsq.rpow_const (Or.inl hne)

theorem weight_fderiv_radialTangent (lambda : ℝ) (q : Space) (hq : q ≠ 0) (i : Fin 3) :
    fderiv ℝ (fun x : Space => ‖x‖ ^ (-lambda)) q (radialTangent q i) = 0 := by
  rw [(weight_hasFDerivAt lambda q hq).fderiv, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, innerSL_apply, inner_radialTangent q hq i, smul_zero,
    smul_zero]

/-- Step (1): the angular profile x ↦ G (‖x‖⁻¹ • x) is differentiable at q ≠ 0. -/
theorem profile_differentiableAt (G : Space → V) (hG : Differentiable ℝ G)
    (q : Space) (hq : q ≠ 0) :
    DifferentiableAt ℝ (fun x : Space => G (‖x‖⁻¹ • x)) q := by
  have hnorm : DifferentiableAt ℝ (fun x : Space => ‖x‖) q :=
    (contDiffAt_norm ℝ hq).differentiableAt le_rfl
  have hdir : DifferentiableAt ℝ (fun x : Space => ‖x‖⁻¹ • x) q :=
    (hnorm.inv (norm_ne_zero_iff.mpr hq)).smul differentiableAt_id
  exact (hG _).comp q hdir

/-- Steps (2),(3): the weighted tangential covariant derivative factors. -/
theorem nablaRadialTangent_factor (lambda : ℝ) (G : Space → V) (hG : Differentiable ℝ G)
    (q : Space) (hq : q ≠ 0) (i : Fin 3) :
    nablaRadialTangent (fun x : Space => ‖x‖ ^ (-lambda) • G (‖x‖⁻¹ • x)) q i =
      ‖q‖ ^ (-lambda) • nablaRadialTangent (fun x : Space => G (‖x‖⁻¹ • x)) q i := by
  have ha := (weight_hasFDerivAt lambda q hq).differentiableAt
  have hh := profile_differentiableAt G hG q hq
  simp only [nablaRadialTangent]
  rw [fderiv_smul ha hh]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [weight_fderiv_radialTangent lambda q hq i, zero_smul, add_zero, diagonalAd_smul,
    smul_add]

/-- Step (5): collecting the scalar through the continuous linear frame maps. -/
theorem collect_scalar (r c : ℝ) (X0 X1 X2 Y0 Y1 Y2 : V) :
    r • (c • X2 + gamma1 (c • X0) + gamma2 (c • X1) + rho1 (c • Y0) + rho2 (c • Y1) +
        rho3 (c • Y2)) =
      c • r • (X2 + gamma1 X0 + gamma2 X1 + rho1 Y0 + rho2 Y1 + rho3 Y2) := by
  rw [smul_comm c r]
  congr 1
  simp only [map_smul, smul_add]

theorem angularAtRadius_factor (lambda : ℝ) (G : Space → V) (hG : Differentiable ℝ G)
    (q : Space) (hq : q ≠ 0) :
    angularAtRadius (fun x : Space => ‖x‖ ^ (-lambda) • G (‖x‖⁻¹ • x)) q =
      ‖q‖ ^ (-lambda) • angularAtRadius (fun x : Space => G (‖x‖⁻¹ • x)) q := by
  simp only [angularAtRadius]
  rw [nablaRadialTangent_factor lambda G hG q hq 0, nablaRadialTangent_factor lambda G hG q hq 1,
    nablaRadialTangent_factor lambda G hG q hq 2]
  simp only [diagonalAd_smul]
  exact collect_scalar _ _ _ _ _ _ _ _

end Input1AngularFactor060
