import Input1FrameDifferential027
import Input1HeightBalance034
set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWKerRealSourceBindCore717 MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
noncomputable section
namespace Input1AngularBounds034

noncomputable def correction (xi : Core) (p : Sphere) (j : Fin 3) : V :=
  (if j = 2 then (1 : ℝ) else 0) • ((tau p)⁻¹ • xi.val p) - p.val j • xi.val p

theorem value_cancel (xi : Core) (p : Sphere) :
    tau p • ((tau p)⁻¹ • xi.val p) = xi.val p := by
  by_cases h : tau p = 0
  · rw [Input1InverseHeightDerivative034.core_zero_at_height_zero xi p h]; simp
  · rw [smul_smul, mul_inv_cancel₀ h, one_smul]

theorem correction_literal (xi : Core) (p : Sphere) (j : Fin 3) :
    correction xi p j = ((tau p)⁻¹ *
      ((if j = 2 then (1 : ℝ) else 0) - p.val j * tau p)) • xi.val p := by
  by_cases h : tau p = 0
  · rw [Input1InverseHeightDerivative034.core_zero_at_height_zero xi p h]
    simp [correction, Input1InverseHeightDerivative034.core_zero_at_height_zero xi p h]
  · simp only [correction, smul_smul, ← sub_smul]
    congr 1
    field_simp
    <;> ring

theorem correction_continuous (xi : Core) (j : Fin 3) :
    Continuous (fun p => correction xi p j) := by
  obtain ⟨eta, hv, _⟩ := Input1InverseHeightDerivative034.inverse_height_core_derivative xi
  have hc : Continuous (fun p => (tau p)⁻¹ • xi.val p) := by
    simpa only [← hv] using core_continuous eta
  exact (continuous_const.smul hc).sub ((continuous_coordinate j).smul (core_continuous xi))

theorem correction_terms_integrable (xi : Core) (j : Fin 3) :
    Integrable (fun p => ‖correction xi p j‖ ^ 2) area ∧
    Integrable (fun p => ⟪nablaS xi p j, correction xi p j⟫_ℝ) area := by
  constructor
  · exact ((correction_continuous xi j).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((nablaS_continuous xi j).inner (correction_continuous xi j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem correction_cross (xi : Core) (p : Sphere) :
    (∑ j : Fin 3, ⟪nablaS xi p j, correction xi p j⟫_ℝ) =
      ⟪nablaS xi p 2, (tau p)⁻¹ • xi.val p⟫_ℝ := by
  have h := congrArg (fun v : V => ⟪v, xi.val p⟫_ℝ)
    (Input1FrameDifferential027.nablaS_tangent_contraction xi p)
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h
  simp only [correction, inner_sub_right, real_inner_smul_right,
    Fin.sum_univ_three] at h ⊢
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    if_false, if_true, zero_mul, one_mul, zero_sub] at h ⊢
  linarith

theorem correction_square (xi : Core) (p : Sphere) :
    (∑ j : Fin 3, ‖correction xi p j‖ ^ 2) =
      ‖(tau p)⁻¹ • xi.val p‖ ^ 2 - ‖xi.val p‖ ^ 2 := by
  have hs := KWKerRealRadialBind718.sphere_squares p
  have hc := Input1HeightBalance034.height_cancel xi p
  simp only [correction, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, Fin.sum_univ_three]
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    if_false, if_true, zero_mul, one_mul, zero_pow, one_pow, zero_sub, sub_zero]
  change p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2 = 1 at hs
  change p.val 2 * (tau p)⁻¹ * ‖xi.val p‖ ^ 2 = ‖xi.val p‖ ^ 2 at hc
  linear_combination ‖xi.val p‖ ^ 2 * hs - 2 * hc

theorem square_pointwise (xi : Core) (a : ℝ) (p : Sphere) :
    (∑ j : Fin 3, ‖nablaS xi p j - a • correction xi p j‖ ^ 2) =
      (∑ j : Fin 3, ‖nablaS xi p j‖ ^ 2) -
      (2*a) * ⟪nablaS xi p 2, (tau p)⁻¹ • xi.val p⟫_ℝ +
      a^2 * (‖(tau p)⁻¹ • xi.val p‖^2 - ‖xi.val p‖^2) := by
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, correction_cross, correction_square]
  ring

theorem square_integrable (xi : Core) (a : ℝ) :
    Integrable (fun p : Sphere => ∑ j : Fin 3,
      ‖nablaS xi p j - a • correction xi p j‖ ^ 2) area := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact continuous_finset_sum _ (fun j _ =>
    ((nablaS_continuous xi j).sub (continuous_const.smul (correction_continuous xi j))).norm.pow 2)

theorem square_integral (xi : Core) (a : ℝ) :
    (∫ p : Sphere, (∑ j : Fin 3, ‖nablaS xi p j - a • correction xi p j‖ ^ 2) ∂area) =
      energy2 xi - a * (hardy2 xi + mass2 xi) + a^2 * (hardy2 xi - mass2 xi) := by
  have hb := Input1HeightBalance034.height_balance xi
  have he := energy2_integrable xi
  have hh := hardy2_integrable xi
  have hm := mass2_integrable xi
  simp_rw [square_pointwise]
  have e1 : (∫ p : Sphere, (∑ j : Fin 3, ‖nablaS xi p j‖ ^ 2) -
      (2*a) * ⟪nablaS xi p 2, (tau p)⁻¹ • xi.val p⟫_ℝ +
      a^2 * (‖(tau p)⁻¹ • xi.val p‖^2 - ‖xi.val p‖^2) ∂area) =
      (∫ p : Sphere, (∑ j : Fin 3, ‖nablaS xi p j‖ ^ 2) -
      (2*a) * ⟪nablaS xi p 2, (tau p)⁻¹ • xi.val p⟫_ℝ ∂area) +
      ∫ p : Sphere, a^2 * (‖(tau p)⁻¹ • xi.val p‖^2 - ‖xi.val p‖^2) ∂area :=
    integral_add (he.sub (hb.1.const_mul (2*a))) ((hh.sub hm).const_mul (a^2))
  have e2 : (∫ p : Sphere, (∑ j : Fin 3, ‖nablaS xi p j‖ ^ 2) -
      (2*a) * ⟪nablaS xi p 2, (tau p)⁻¹ • xi.val p⟫_ℝ ∂area) =
      energy2 xi - ∫ p : Sphere, (2*a) * ⟪nablaS xi p 2, (tau p)⁻¹ • xi.val p⟫_ℝ ∂area :=
    integral_sub he (hb.1.const_mul (2*a))
  have e3 : (∫ p : Sphere, ‖(tau p)⁻¹ • xi.val p‖^2 - ‖xi.val p‖^2 ∂area) =
      hardy2 xi - mass2 xi := integral_sub hh hm
  rw [e1, e2, integral_const_mul, integral_const_mul, e3]
  change energy2 xi - (2*a) * _ + a^2 * (hardy2 xi - mass2 xi) = _
  linear_combination -a * hb.2

theorem angular_bounds : KWKerRealSourceBindCore717.IAngular := by
  intro xi
  have h (a : ℝ) : 0 ≤ energy2 xi - a * (hardy2 xi + mass2 xi) +
      a^2 * (hardy2 xi - mass2 xi) := by
    rw [← square_integral xi a]
    apply integral_nonneg
    intro p
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h1 := h 1
  have h2 := h (1/2)
  have hm := mass2_nonneg xi
  constructor <;> nlinarith
end Input1AngularBounds034
