import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
set_option autoImplicit false
open scoped BigOperators RealInnerProductSpace
namespace Input1AnnularTrace011
abbrev E := EuclideanSpace ℝ (Fin 3)
noncomputable def axis (i : Fin 3) : E := EuclideanSpace.single i 1
noncomputable def radial (x : E) : E := ‖x‖⁻¹ • x
noncomputable def tangent (p : E) (j : Fin 3) : E := axis j - p j • p

theorem norm_derivative (x : E) (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg x)] at h
  convert h using 1
  · ext y
    exact (Real.sqrt_sq (norm_nonneg y)).symm
  · ext y
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply, smul_eq_mul]
    field_simp <;> ring

theorem radial_derivative (x : E) (hx : x ≠ 0) :
    HasFDerivAt radial
      (‖x‖⁻¹ • ContinuousLinearMap.id ℝ E -
        (‖x‖⁻¹ • innerSL ℝ (radial x)).smulRight (radial x)) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h := ((hasDerivAt_inv hn).comp_hasFDerivAt x (norm_derivative x hx)).smul
    (hasFDerivAt_id x)
  convert h using 1
  ext v k
  simp [radial, ContinuousLinearMap.smulRight_apply, inner_smul_left, smul_smul]
  <;> field_simp <;> ring

theorem radial_unit (x : E) (hx : x ≠ 0) : ‖radial x‖ = 1 := by
  simp [radial, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem reconstruct (p : E) : (∑ i, p i • axis i) = p := by
  ext k
  change (EuclideanSpace.proj (𝕜 := ℝ) k) (∑ i, p i • axis i) = p k
  rw [map_sum]
  simp [axis, EuclideanSpace.single_apply]

theorem unit_coords (p : E) (hp : ‖p‖ = 1) : ∑ i, p i * p i = 1 := by
  have h := real_inner_self_eq_norm_sq p
  rw [PiLp.inner_apply] at h
  simpa [hp] using h
end Input1AnnularTrace011
