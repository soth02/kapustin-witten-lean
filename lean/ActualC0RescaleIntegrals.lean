import ActualC0RescaleEquation

noncomputable section
namespace KWActualC0Rescale
open KWTargetPerturbation KWTargetEnergy KWAlignedAugmentedSource
open KWA1Operator KWA2QuadraticAlgebra KWA3ConstantPrincipalRows
open KWA3EuclideanCoordinates KWA3HeightForcingLp KWA3CriticalGeometry
open KWA3CriticalL4 KWA3RescaledHolderJets KWA3QuantitativeLocalC0
open MeasureTheory Set
open scoped ContDiff ENNReal

/-- Equality of the actual 24-component normalized field and the generic
critical rescaling used in the four-dimensional Jacobian theorem. -/
theorem normalized_euclidean_field (p : Point) (v : Correction) :
    euclideanState ∘ correctionValue (rescaleCorrection p v) =
      rescaledValue p (p 3) (euclideanState ∘ correctionValue v) := by
  funext z
  simp only [Function.comp_apply,rescale_value,map_smul,rescaledValue,dilationTranslation]

/-- Exact critical L4 equality, on the original physical measure and balls. -/
theorem normalized_L4 (p : Point) (hp : p ∈ halfSpace) (v : Correction) :
    eLpNorm (euclideanState ∘ correctionValue (rescaleCorrection p v)) 4
      normalizedMeasure = localL4 v p := by
  rw [normalized_euclidean_field,critical_eLpNorm p (p 3) hp,
    ← physical_ball_measure p hp]
  rfl

/-- The finite L4 hypothesis transfers with actual measurability supplied by
the smooth field, rather than inferred from a totalized norm. -/
theorem normalized_memLp (p : Point) (hp : p ∈ halfSpace) (v : Correction)
    (hv : SmoothCorrection v)
    (h4 : MemLp (euclideanState ∘ correctionValue v) 4
      (halfSpaceMeasure.restrict (euclideanBall p (p 3/4)))) :
    MemLp (euclideanState ∘ correctionValue (rescaleCorrection p v)) 4
      normalizedMeasure := by
  refine ⟨?_,?_⟩
  · exact (euclideanState.continuous.comp_continuousOn
      (rescale_smooth p hp v hv).continuousOn).aestronglyMeasurable
        normalizedBall_measurable
  · rw [normalized_L4 p hp v]
    exact h4.2

theorem normalized_center (p : Point) (hp : p ∈ halfSpace) (v : Correction) :
    ‖euclideanState (correctionValue (rescaleCorrection p v) 0)‖ =
      p 3 * ‖euclideanState (correctionValue v p)‖ := by
  rw [rescale_value,smul_zero,add_zero,map_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos hp]

/-- These are exactly the three finite norms in ClassicalLocalC0. In particular
the forcing remains in L3 and L6 and is not strengthened to a supremum bound. -/
theorem normalized_data (B v : Correction) (hv : SmoothCorrection v)
    (p : Point) (hp : p ∈ halfSpace)
    (h4 : MemLp (euclideanState ∘ correctionValue v) 4
      (halfSpaceMeasure.restrict (euclideanBall p (p 3/4))))
    (h3 : MemLp (rescaledForcing p (physicalForcing B)) 3 normalizedMeasure)
    (h6 : MemLp (rescaledForcing p (physicalForcing B)) 6 normalizedMeasure) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (correctionValue (rescaleCorrection p v)) normalizedBall ∧
    MemLp (euclideanState ∘ correctionValue (rescaleCorrection p v)) 4
      normalizedMeasure ∧
    MemLp (rescaledForcing p (physicalForcing B)) 3 normalizedMeasure ∧
    MemLp (rescaledForcing p (physicalForcing B)) 6 normalizedMeasure ∧
    (eLpNorm (euclideanState ∘ correctionValue (rescaleCorrection p v)) 4
      normalizedMeasure).toReal +
      (eLpNorm (rescaledForcing p (physicalForcing B)) 3 normalizedMeasure).toReal +
      (eLpNorm (rescaledForcing p (physicalForcing B)) 6 normalizedMeasure).toReal =
        localSize B v p := by
  refine ⟨rescale_smooth p hp v hv,normalized_memLp p hp v hv h4,h3,h6,?_⟩
  rw [normalized_L4 p hp v]
  rfl

end KWActualC0Rescale
