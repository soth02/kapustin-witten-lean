import Input1UpperGraphGeometry1547
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Input1UpperGraphGeometry1547
namespace Input1UpperHeightDerivative1551

theorem height_hasFDerivAt (z : E) (hz : z ∈ B) :
  HasFDerivAt height
    (-(height z)⁻¹ •
      (z 0 • (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ) +
       z 1 • (EuclideanSpace.proj (1 : Fin 2) : E →L[ℝ] ℝ))) z := by
  have h0 := (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).hasFDerivAt (x := z)
  have h1 := (EuclideanSpace.proj (1 : Fin 2) : E →L[ℝ] ℝ).hasFDerivAt (x := z)
  have hc : HasFDerivAt (fun _ : E => (1 : ℝ)) (0 : E →L[ℝ] ℝ) z :=
    hasFDerivAt_const _ _
  have hr := (hc.sub (h0.mul h0)).sub (h1.mul h1)
  have hp : 1 - (EuclideanSpace.proj (0 : Fin 2)) z * (EuclideanSpace.proj (0 : Fin 2)) z -
      (EuclideanSpace.proj (1 : Fin 2)) z * (EuclideanSpace.proj (1 : Fin 2)) z ≠ (0 : ℝ) := by
    change 1 - z 0 * z 0 - z 1 * z 1 ≠ 0
    simpa only [pow_two] using ne_of_gt (radicand_pos z hz)
  have hs := hr.sqrt hp
  convert hs using 1
  · ext x
    change Real.sqrt (1 - x 0 ^ 2 - x 1 ^ 2) =
      Real.sqrt (1 - x 0 * x 0 - x 1 * x 1)
    simp only [pow_two]
  · ext v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply, smul_eq_mul]
    change -(height z)⁻¹ * (z 0 * v 0 + z 1 * v 1) =
      (1 / (2 * Real.sqrt (1 - z 0 * z 0 - z 1 * z 1))) *
        (0 - (z 0 * v 0 + z 0 * v 0) - (z 1 * v 1 + z 1 * v 1))
    rw [← pow_two (z 0), ← pow_two (z 1)]
    change _ = (1 / (2 * height z)) * _
    field_simp
    <;> ring
end Input1UpperHeightDerivative1551
