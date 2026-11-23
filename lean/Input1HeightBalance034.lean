import Input1CoreIBP021
import CoreDifferential717
import Input1InverseHeightDerivative034
set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWKerRealSourceBindCore717 MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
namespace Input1HeightBalance034

/-- Height cancellation on the full sphere. Off the equator `tau p * (tau p)⁻¹ = 1`;
on the equator the Core section vanishes (closed support in the open upper
hemisphere), so both sides are zero. No division by zero height is used. -/
theorem height_cancel (xi : Core) (p : Sphere) :
    tau p * (tau p)⁻¹ * ‖xi.val p‖ ^ 2 = ‖xi.val p‖ ^ 2 := by
  by_cases hp : tau p = 0
  · rw [Input1InverseHeightDerivative034.core_zero_at_height_zero xi p hp]; simp
  · rw [mul_inv_cancel₀ hp, one_mul]

/-- Scalar algebra for the second paired-IBP integrand, with the height `t`, the
section value `x` and the covariant derivative `g` as free variables. The only
input is the height-cancellation identity `hc`. -/
theorem second_integrand_algebra (t : ℝ) (x g : V)
    (hc : t * t⁻¹ * ‖x‖ ^ 2 = ‖x‖ ^ 2) :
    ⟪x, t⁻¹ • g - ((t⁻¹) ^ 2 * (1 - t * t)) • x⟫_ℝ =
      (⟪g, t⁻¹ • x⟫_ℝ - ‖t⁻¹ • x‖ ^ 2) + ‖x‖ ^ 2 := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_comm x g]
  linear_combination (t * t⁻¹ + 1) * hc

/-- Pointwise form of the second paired-IBP integrand at `j = 2` for the
inverse-height witness `eta`, using its literal derivative law. -/
theorem second_integrand (xi eta : Core)
    (hder : ∀ (p : Sphere) (j : Fin 3),
      nablaS eta p j = (tau p)⁻¹ • nablaS xi p j -
        (((tau p)⁻¹) ^ 2 *
          ((if j = (2 : Fin 3) then (1 : ℝ) else 0) - p.val j * tau p)) • xi.val p)
    (p : Sphere) :
    ⟪xi.val p, nablaS eta p 2⟫_ℝ =
      (⟪nablaS xi p 2, (tau p)⁻¹ • xi.val p⟫_ℝ - ‖(tau p)⁻¹ • xi.val p‖ ^ 2) +
        ‖xi.val p‖ ^ 2 := by
  rw [hder p 2, if_pos rfl]
  exact second_integrand_algebra (tau p) (xi.val p) (nablaS xi p 2) (height_cancel xi p)

/-- Pointwise form of the right-hand paired-IBP integrand at `j = 2`. -/
theorem third_integrand (xi : Core) (p : Sphere) :
    p.val 2 * ⟪xi.val p, (tau p)⁻¹ • xi.val p⟫_ℝ = ‖xi.val p‖ ^ 2 := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ← mul_assoc]
  exact height_cancel xi p

/-- WB034: the actual inverse-height covariant integral balance on the actual
angular Core. The weighted pairing is integrable for `area` and twice its integral
is `hardy2 xi + mass2 xi`. -/
theorem height_balance (xi : Core) :
    Integrable (fun p : Sphere =>
      ⟪nablaS xi p 2, (tau p)⁻¹ • xi.val p⟫_ℝ) area ∧
      2 * (∫ p : Sphere, ⟪nablaS xi p 2, (tau p)⁻¹ • xi.val p⟫_ℝ ∂area) =
        hardy2 xi + mass2 xi := by
  obtain ⟨eta, hval, hder⟩ :=
    Input1InverseHeightDerivative034.inverse_height_core_derivative xi
  obtain ⟨ha, _hb, _hc, he⟩ := Input1CoreIBP021.core_pairing_ibp_upper xi eta 2
  have fa : (fun p : Sphere => ⟪nablaS xi p 2, eta.val p⟫_ℝ) =
      fun p => ⟪nablaS xi p 2, (tau p)⁻¹ • xi.val p⟫_ℝ := by
    funext p; rw [hval p]
  have fb : (fun p : Sphere => ⟪xi.val p, nablaS eta p 2⟫_ℝ) =
      fun p => (⟪nablaS xi p 2, (tau p)⁻¹ • xi.val p⟫_ℝ - ‖(tau p)⁻¹ • xi.val p‖ ^ 2) +
        ‖xi.val p‖ ^ 2 := by
    funext p; exact second_integrand xi eta hder p
  have fc : (fun p : Sphere => p.val 2 * ⟪xi.val p, eta.val p⟫_ℝ) =
      fun p => ‖xi.val p‖ ^ 2 := by
    funext p; rw [hval p]; exact third_integrand xi p
  rw [fa] at ha he
  rw [fb, fc] at he
  have hH := hardy2_integrable xi
  have hM := mass2_integrable xi
  have e1 : (∫ p : Sphere, (⟪nablaS xi p 2, (tau p)⁻¹ • xi.val p⟫_ℝ -
        ‖(tau p)⁻¹ • xi.val p‖ ^ 2) + ‖xi.val p‖ ^ 2 ∂area) =
      (∫ p : Sphere, ⟪nablaS xi p 2, (tau p)⁻¹ • xi.val p⟫_ℝ -
        ‖(tau p)⁻¹ • xi.val p‖ ^ 2 ∂area) + ∫ p : Sphere, ‖xi.val p‖ ^ 2 ∂area :=
    integral_add (ha.sub hH) hM
  have e2 : (∫ p : Sphere, ⟪nablaS xi p 2, (tau p)⁻¹ • xi.val p⟫_ℝ -
        ‖(tau p)⁻¹ • xi.val p‖ ^ 2 ∂area) =
      (∫ p : Sphere, ⟪nablaS xi p 2, (tau p)⁻¹ • xi.val p⟫_ℝ ∂area) -
        ∫ p : Sphere, ‖(tau p)⁻¹ • xi.val p‖ ^ 2 ∂area :=
    integral_sub ha hH
  rw [e1, e2] at he
  refine ⟨ha, ?_⟩
  unfold hardy2 mass2
  linarith

end Input1HeightBalance034
