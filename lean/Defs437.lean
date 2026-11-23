import ScalarData417
import S3212
set_option autoImplicit false
noncomputable section
namespace KWBarrier437
open KWDataExist212 KWMinimumTarget KWTargetApproximation
noncomputable def prodR (p : KWCoordinateLaplacian.Point) : ℝ :=
  Real.sqrt ((p.1-4)^2+p.2.1^2+p.2.2^2) * Real.sqrt ((p.1-(-4))^2+p.2.1^2+p.2.2^2)
noncomputable def upper (p : KWCoordinateLaplacian.Point) : ℝ :=
  Real.log (p.2.2 * (prodR p + p.2.2^2/3))
def E : Prop := ∃ u : KWCoordinateLaplacian.Point → ℝ,
  ScalarSmooth (withScalar u) ∧ S1 (withScalar u) ∧
  ∀ p, 0 < p.2.2 → scal p ≤ u p ∧ u p ≤ upper p
end KWBarrier437
