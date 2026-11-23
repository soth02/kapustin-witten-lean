import Input1WeakAngular042
import Input1WeakDerivative038
import Input1CoreTransforms027
import Input1FrameDifferential027
import Input1HiggsPairing028
set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
namespace Input1CoreSymmetry1538

-- The exact hypothesis-free target is a closed proposition in the original environment.
#check (ISymmetryCore : Prop)
#check ISymmetryCore_integral_iff

theorem frame_clifford (p : Sphere) (v : V) :
    U p (gamma1 v) = gamma1 (Uinv p v) - (2 * p.val 0) • v ∧
    U p (gamma2 v) = gamma2 (Uinv p v) - (2 * p.val 1) • v := by
  constructor <;> ext ⟨r,k⟩ <;> fin_cases r <;>
    simp [U, Uinv, frame, gamma1, gamma2] <;> ring

theorem frame_sum (p : Sphere) (v : V) :
    frame (-1) (tangentProjection p (sigma 2)) v +
      gamma1 (frame (-1) (tangentProjection p (sigma 0)) v) +
      gamma2 (frame (-1) (tangentProjection p (sigma 1)) v) = 2 • v := by
  have hs := sphere_squares p
  ext ⟨r,k⟩
  fin_cases r <;>
    simp [frame, tangentProjection, sigma, PiLp.inner_apply,
      EuclideanSpace.single_apply, Fin.sum_univ_succ, gamma1, gamma2] <;>
    first
    | linear_combination -(v (0,k)) * hs
    | linear_combination -(v (1,k)) * hs
    | linear_combination -(v (2,k)) * hs
    | linear_combination -(v (3,k)) * hs
    | linear_combination -(v (4,k)) * hs
    | linear_combination -(v (5,k)) * hs
    | linear_combination -(v (6,k)) * hs
    | linear_combination -(v (7,k)) * hs

theorem frame_curvature (p : Sphere) (v : V) :
    (2 * p.val 2) • U p v - (2 * p.val 0) • U p (gamma1 v) -
      (2 * p.val 1) • U p (gamma2 v) = 2 • v := by
  have hs := sphere_squares p
  ext ⟨r,k⟩
  fin_cases r <;> simp [U, frame, gamma1, gamma2] <;>
    first
    | linear_combination 2 * (v (0,k)) * hs
    | linear_combination 2 * (v (1,k)) * hs
    | linear_combination 2 * (v (2,k)) * hs
    | linear_combination 2 * (v (3,k)) * hs
    | linear_combination 2 * (v (4,k)) * hs
    | linear_combination 2 * (v (5,k)) * hs
    | linear_combination 2 * (v (6,k)) * hs
    | linear_combination 2 * (v (7,k)) * hs

end Input1CoreSymmetry1538
