import Input1ProjectedHardy
import Input1HomogeneousLift062
set_option autoImplicit false
open MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735 Input1UpperGraphGeometry1547 Input1StepAProjection
open Input1ProjectedHardy
namespace Input1StepAConeRows

theorem cone_scaling (lambda : ℝ) (H : E → V) (c : ℝ) (hc : 0 < c) (x : Space) :
    Input1SameClass.cone lambda H (c • x) = c ^ (-lambda) • Input1SameClass.cone lambda H x :=
  Input1HomogeneousLift062.lift_scaling lambda
    (fun p : Space => frame (-1) p (H ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0,p 1]))) c hc x

theorem projected_scaling (lambda : ℝ) (H : E → V) (c : ℝ) (hc : 0 < c) (x : Space) :
    projectedCone lambda H (c • x) = c ^ (-lambda) • projectedCone lambda H x := by
  unfold projectedCone
  rw [cone_scaling lambda H c hc, map_smul]

/-- Vanishing on every positive unit direction gives both entire Lie-algebra rows
throughout the open cone, using the radial scaling of the original field. -/
theorem rows_of_trace (lambda : ℝ) (H : E → V)
    (htrace : ∀ p ∈ upper, projectedCone lambda H p.val = 0)
    (q : Space) (hq : 0 < q 2) :
    (∀ j : Fin 3, Input1SameClass.cone lambda H q (2,j) = 0) ∧
    (∀ j : Fin 3, Input1SameClass.cone lambda H q (7,j) = 0) := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  let p : Sphere := ⟨‖q‖⁻¹ • q, by
    simpa only [Metric.mem_sphere, dist_zero_right] using Input1ConeEquation061.normalized_norm q hq0⟩
  have hp : p ∈ upper := Input1ConeEquation061.normalized_upper q hq
  have hre : ‖q‖ • p.val = q := by
    change ‖q‖ • (‖q‖⁻¹ • q) = q
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq0), one_smul]
  apply (P27_eq_zero_iff _).mp
  change projectedCone lambda H q = 0
  calc
    projectedCone lambda H q = projectedCone lambda H (‖q‖ • p.val) := congrArg _ hre.symm
    _ = ‖q‖ ^ (-lambda) • projectedCone lambda H p.val :=
      projected_scaling lambda H _ (norm_pos_iff.mpr hq0) _
    _ = 0 := by rw [htrace p hp, smul_zero]

end Input1StepAConeRows
#print axioms Input1StepAConeRows.rows_of_trace
