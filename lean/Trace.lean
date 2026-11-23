import Geometry
set_option autoImplicit false
open scoped BigOperators RealInnerProductSpace
namespace Input1AnnularTrace011
noncomputable def trace (L : E →L[ℝ] E) : ℝ :=
  ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i) (L (axis i))
@[simp] theorem trace_add (L M : E →L[ℝ] E) : trace (L + M) = trace L + trace M := by
  simp [trace, Finset.sum_add_distrib]
@[simp] theorem trace_neg (L : E →L[ℝ] E) : trace (-L) = -trace L := by
  simp [trace]
@[simp] theorem trace_sub (L M : E →L[ℝ] E) : trace (L - M) = trace L - trace M := by
  simp [sub_eq_add_neg]
@[simp] theorem trace_smul (a : ℝ) (L : E →L[ℝ] E) : trace (a • L) = a * trace L := by
  simp [trace, Finset.mul_sum]
@[simp] theorem trace_id : trace (ContinuousLinearMap.id ℝ E) = 3 := by
  simp [trace, axis, EuclideanSpace.single_apply]
@[simp] theorem trace_rank (L : E →L[ℝ] ℝ) (p : E) : trace (L.smulRight p) = L p := by
  conv_rhs => rw [← reconstruct p]
  simp only [map_sum, map_smul, smul_eq_mul]
  simp [trace, ContinuousLinearMap.smulRight_apply, mul_comm]

noncomputable def normalMap (a : ℝ) (p : E) : E →L[ℝ] E :=
  a • ContinuousLinearMap.id ℝ E - (a • innerSL ℝ p).smulRight p

theorem normalMap_self (a : ℝ) (p : E) (hp : ‖p‖ = 1) : normalMap a p p = 0 := by
  simp only [normalMap, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply,
    smul_eq_mul, real_inner_self_eq_norm_sq, hp]
  simp

theorem inner_tangent (p : E) (hp : ‖p‖ = 1) (j : Fin 3) : ⟪p, tangent p j⟫ = 0 := by
  rw [tangent, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hp]
  simp [axis, EuclideanSpace.inner_single_right]

theorem normalMap_tangent (a : ℝ) (p : E) (hp : ‖p‖ = 1) (j : Fin 3) :
    normalMap a p (tangent p j) = a • tangent p j := by
  simp only [normalMap, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply,
    inner_tangent p hp j, smul_eq_mul, mul_zero, zero_smul, sub_zero]

theorem trace_normalMap (a : ℝ) (p : E) (hp : ‖p‖ = 1) :
    trace (normalMap a p) = 2 * a := by
  simp only [normalMap, trace_sub, trace_smul, trace_id, trace_rank,
    ContinuousLinearMap.smul_apply, innerSL_apply, real_inner_self_eq_norm_sq, hp, smul_eq_mul]
  ring

theorem trace_tangent_derivative (a : ℝ) (p : E) (hp : ‖p‖ = 1) (j : Fin 3) :
    trace (-(p j • normalMap a p +
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (normalMap a p)).smulRight p)) =
      -2 * a * p j := by
  rw [trace_neg, trace_add, trace_smul, trace_normalMap a p hp, trace_rank]
  simp only [ContinuousLinearMap.comp_apply, normalMap_self a p hp, map_zero, add_zero]
  ring

theorem trace_product (a c d b : ℝ) (p : E) (hp : ‖p‖ = 1)
    (A : E →L[ℝ] ℝ) (j : Fin 3) :
    trace ((c * b) • (-(p j • normalMap a p +
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (normalMap a p)).smulRight p)) +
      (c • A.comp (normalMap a p) + b • (d • innerSL ℝ p)).smulRight (tangent p j)) =
      c * a * (A (tangent p j) - 2 * p j * b) := by
  rw [trace_add, trace_smul, trace_tangent_derivative a p hp j, trace_rank]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, normalMap_tangent a p hp j, map_smul,
    innerSL_apply, inner_tangent p hp j, smul_eq_mul, mul_zero, add_zero]
  ring
end Input1AnnularTrace011
