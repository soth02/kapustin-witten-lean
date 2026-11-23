import Input1AngularBounds034
import Input1FrameAlgebra027
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
namespace Input1FrameEnergy039

/-- Adjoint of the frame numerator for an ARBITRARY q : Space (not only a
sphere point): the transpose frame (-1) is the adjoint of frame 1. Same finite
algebra as Input1FrameAlgebra027.Uinv_adjoint, from gamma_skew. -/
theorem frame_adjoint (q : Space) (v w : V) :
    ⟪frame (-1) q v, w⟫_ℝ = ⟪v, frame 1 q w⟫_ℝ := by
  have h1 : ⟪gamma1 v, w⟫_ℝ = -⟪v, gamma1 w⟫_ℝ := Input1FrameAlgebra027.gamma_skew 0 v w
  have h2 : ⟪gamma2 v, w⟫_ℝ = -⟪v, gamma2 w⟫_ℝ := Input1FrameAlgebra027.gamma_skew 1 v w
  simp [frame, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h1, h2]

/-- Arbitrary-q frame norm identity: |frame(-1) q v|^2 = |q|^2 |v|^2. -/
theorem frame_norm_sq (q : Space) (v : V) :
    ‖frame (-1) q v‖ ^ 2 = (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frame_adjoint, frame_inverse_numerator',
    real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- The literal inverse frame is a pointwise isometry at every sphere point. -/
theorem Uinv_norm_sq (p : Sphere) (v : V) : ‖Uinv p v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [Uinv, frame_norm_sq, sphere_squares, one_mul]

/-- Sum of the squared lengths of the three projected Cartesian directions:
sum_j |sigma_j - p_j p|^2 = 3 - 2|p|^2 + |p|^4 = 2 on the unit sphere. -/
theorem tangent_sq_sum (p : Sphere) :
    (∑ j : Fin 3, ((tangentProjection p (sigma j)) 0 ^ 2 +
      (tangentProjection p (sigma j)) 1 ^ 2 +
      (tangentProjection p (sigma j)) 2 ^ 2)) = 2 := by
  have hs := sphere_squares p
  simp [Fin.sum_univ_succ, tangentProjection, sigma, PiLp.inner_apply,
    EuclideanSpace.single_apply]
  linear_combination (p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2 - 1) * hs

/-- The correction terms of the accepted product rule: their squares sum to
exactly 2 |xi(p)|^2 (the correction is kept, not erased). -/
theorem correction_sq_sum (xi : Core) (p : Sphere) :
    (∑ j : Fin 3, ‖frame (-1) (tangentProjection p (sigma j)) (xi.val p)‖ ^ 2) =
      2 * ‖xi.val p‖ ^ 2 := by
  have h := tangent_sq_sum p
  simp only [frame_norm_sq]
  rw [← Finset.sum_mul, h]

theorem norm_add_sq_le_two (a b : V) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_sq_real a b
  have h2 := norm_sub_sq_real a b
  linarith [sq_nonneg ‖a - b‖]

/-- Pointwise transformed energy density <= 2 * original density + 4 * mass density,
at every point of the full sphere. -/
theorem density_bound (xi : Core) (p : Sphere) :
    (∑ j : Fin 3, ‖nablaS (UinvCore xi) p j‖ ^ 2) ≤
      2 * (∑ j : Fin 3, ‖nablaS xi p j‖ ^ 2) + 4 * ‖xi.val p‖ ^ 2 := by
  calc (∑ j : Fin 3, ‖nablaS (UinvCore xi) p j‖ ^ 2)
      = ∑ j : Fin 3, ‖Uinv p (nablaS xi p j) +
          frame (-1) (tangentProjection p (sigma j)) (xi.val p)‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Input1FrameDifferential027.UinvCore_nablaS]
    _ ≤ ∑ j : Fin 3, (2 * ‖Uinv p (nablaS xi p j)‖ ^ 2 +
          2 * ‖frame (-1) (tangentProjection p (sigma j)) (xi.val p)‖ ^ 2) :=
        Finset.sum_le_sum (fun j _ => norm_add_sq_le_two _ _)
    _ = 2 * (∑ j : Fin 3, ‖nablaS xi p j‖ ^ 2) + 4 * ‖xi.val p‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          correction_sq_sum]
        simp only [Uinv_norm_sq]
        ring

/-- Integrability of the pointwise majorant (existing Core energy and mass
integrabilities; continuous fields on the compact sphere). -/
theorem bound_integrable (xi : Core) :
    Integrable (fun p : Sphere =>
      2 * (∑ j : Fin 3, ‖nablaS xi p j‖ ^ 2) + 4 * ‖xi.val p‖ ^ 2) area :=
  Integrable.add ((energy2_integrable xi).const_mul 2) ((mass2_integrable xi).const_mul 4)

/-- Typed splitting of the majorant integral. -/
theorem bound_integral (xi : Core) :
    (∫ p : Sphere, (2 * (∑ j : Fin 3, ‖nablaS xi p j‖ ^ 2) +
      4 * ‖xi.val p‖ ^ 2) ∂area) = 2 * energy2 xi + 4 * mass2 xi := by
  rw [integral_add ((energy2_integrable xi).const_mul 2)
    ((mass2_integrable xi).const_mul 4), integral_const_mul, integral_const_mul]
  rfl

theorem energy2_unfold (xi : Core) :
    energy2 xi = ∫ p : Sphere, (∑ j : Fin 3, ‖nablaS xi p j‖ ^ 2) ∂area := rfl

/-- Integrated form: E(Uinv xi) <= 2 E(xi) + 4 M(xi). -/
theorem energy_mass_bound (xi : Core) :
    energy2 (UinvCore xi) ≤ 2 * energy2 xi + 4 * mass2 xi := by
  rw [energy2_unfold (UinvCore xi), ← bound_integral xi]
  exact integral_mono (energy2_integrable (UinvCore xi)) (bound_integrable xi)
    (fun p => density_bound xi p)

theorem inverse_frame_energy_bound (xi : Core) :
    energy2 (UinvCore xi) ≤ 4 * energy2 xi := by
  have h1 := energy_mass_bound xi
  have h2 := (Input1AngularBounds034.angular_bounds xi).1
  linarith
end Input1FrameEnergy039
