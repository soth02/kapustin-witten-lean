import A3PhysicalWeakField
import A2QuadraticCoefficients

noncomputable section
namespace KWA3PhysicalNonlinear
open KWTargetPerturbation KWTargetEnergy KWTargetApproximation KWRegularityImports
open KWA3EnergyCarrier KWA1Operator KWA3WeakValue KWA3UnweightBounds KWA3PhysicalWeakField
open KWAlignedAugmentedSource KWWeightedAugmentedSource KWA1JetCoefficients
open KWA2QuadraticCoefficients KWA2AlignedQuadratic KWA2QuadraticAlgebra

/-- Finite transport of the quadratic output requires no derivatives of the correction. -/
theorem quadratic_transport (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (u : Correction) (p : Point) (hp : p ∈ halfSpace) :
    weightedCoefficient d s nu p
      (correctionValue (weightedCorrection nu u) p)
      (correctionValue (weightedCorrection nu u) p) =
    (weight nu (p 3))⁻¹ • outputMap (jacobian (alignment d s) p)
      (bilinear (correctionValue (inverseCorrection d s u) (alignment d s p))
        (correctionValue (inverseCorrection d s u) (alignment d s p))) := by
  rw [← weighted_coefficient_core d s nu u hg p hp]
  change (weight nu (p 3))⁻¹ • outputMap (jacobian (alignment d s) p)
      (quadratic (correctionValue (inverseCorrection d s u) (alignment d s p))) = _
  rw [quadratic_eq_bilinear]

/-- The actual normalized carrier quadratic term is the weighted physical quadratic term.
There is no smoothness premise on the L4 representative. -/
theorem valueField_quadratic_transport (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (X : EnergyCarrier nu) (p : Point) (hp : p ∈ halfSpace) :
    weightedCoefficient d s nu p (correctionValue (valueField nu X) p)
      (correctionValue (valueField nu X) p) =
    (weight nu (p 3))⁻¹ • outputMap (jacobian (alignment d s) p)
      (bilinear (correctionValue (physicalField d s nu X) (alignment d s p))
        (correctionValue (physicalField d s nu X) (alignment d s p))) := by
  have h := quadratic_transport d s hg nu (unweightedField nu X) p hp
  rw [weight_inverse_on nu X hp] at h
  exact h

theorem correctionPullback_zero (F : Point → Point) :
    correctionPullback F (0 : Correction) = 0 := by
  apply Prod.ext <;> ext p i k <;>
    simp [correctionPullback,oneFormPullback]

/-- The forcing is precisely the weighted actual physical approximation source,
with the moved evaluation point and all output Jacobian minors retained. -/
theorem forcing_transport (d : Data) (s : Amplitude) (nu : ℝ) (p : Point) :
    residual d nu s 0 p =
    (weight nu (p 3))⁻¹ • outputMap (jacobian (alignment d s) p)
      (augmentedSource (approximation d s) 0 (alignment d s p)) := by
  unfold KWRegularityImports.residual
  rw [correctionPullback_zero]
  rfl

/-- The quadratic contribution retains a zero affine-gauge row, including for rough fields. -/
theorem valueField_quadratic_gauge_zero (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (X : EnergyCarrier nu)
    (p : Point) (hp : p ∈ halfSpace) :
    weightedCoefficient d s nu p (correctionValue (valueField nu X) p)
      (correctionValue (valueField nu X) p) 7 = 0 := by
  have h := weighted_coefficient_core d s nu (unweightedField nu X) hg p hp
  rw [weight_inverse_on nu X hp] at h
  rw [← h]
  change (weight nu (p 3))⁻¹ • alignedQuadratic d s (unweightedField nu X) p 7 = 0
  rw [aligned_quadratic_gauge_zero,smul_zero]

end KWA3PhysicalNonlinear

