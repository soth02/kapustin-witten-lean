import A3StaticSlices
import A3ScalarRescaledJets

noncomputable section
namespace KWA3ScalarHessianTransport
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary
open KWTargetScalarResidualInput KWA3ScalarRescaleDefs KWA3ScalarRescaledJets
open KWA3StaticSlices KWTargetOrdinaryTrace

theorem gradientError_time_independent (d : Data) (t s : ℝ) (z : SpatialPoint) :
    gradientError d (insertTime t z) = gradientError d (insertTime s z) := by
  ext i
  fin_cases i <;> dsimp [gradientError] <;>
    rw [scalar_gradient_time_independent d t s z] <;> rfl

/-- Canonical Hessian errors are time independent because their actual slice
functions are. This needs no scalar equation or asymptotic hypothesis. -/
theorem hessianError_time_independent (d : Data) (t s : ℝ) (z : SpatialPoint) :
    hessianError d (insertTime t z) = hessianError d (insertTime s z) := by
  ext i j
  unfold hessianError
  rw [←spatial_derivative_restrict _ t z j,←spatial_derivative_restrict _ s z j]
  have he : (fun q => gradientError d (insertTime t q) i) =
      (fun q => gradientError d (insertTime s q) i) := by
    funext q
    rw [gradientError_time_independent d t s q]
  rw [he]

theorem hessianError_spatial_eq (d : Data) (p q : Point)
    (he : spatialPart p = spatialPart q) : hessianError d p = hessianError d q := by
  rw [←insertTime_spatialPart p,←insertTime_spatialPart q]
  rw [he,hessianError_time_independent d (p 0) (q 0) (spatialPart q)]

def normalizedDisplacement (p q : Point) : Spatial :=
  fun i => (q i.succ-p i.succ)/p 3

theorem transverse_displacement (p q : Point) (hp : p 3 ≠ 0) :
    spatialPart (transversePoint p (p 3) (normalizedDisplacement p q)) = spatialPart q := by
  ext i
  fin_cases i <;> simp [spatialPart,transversePoint,normalizedDisplacement,mul_div_cancel₀, hp]

theorem displacement_norm (p q : Point) (hp : 0 < p 3) :
    ‖normalizedDisplacement p q‖ ≤ dist p q/p 3 := by
  apply (pi_norm_le_iff_of_nonneg (div_nonneg dist_nonneg hp.le)).mpr
  intro i
  change |(q i.succ-p i.succ)/p 3| ≤ _
  rw [abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  calc
    _ ≤ ‖q-p‖ := norm_le_pi_norm (q-p) i.succ
    _ = dist p q := by rw [dist_eq_norm,norm_sub_rev]

theorem rescaled_hessian_field (d : Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (p : Point) (z : Spatial)
    (hp : transversePoint p (p 3) z ∈ KWA3ScalarRemainderEquation.ordinaryRegion d) :
    hessian (rescaledRemainder d p) z =
      (p 3)^2 • hessianError d (transversePoint p (p 3) z) := by
  ext i j
  exact rescaled_hessian d hs p z hp i j

end KWA3ScalarHessianTransport
