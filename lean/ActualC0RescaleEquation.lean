import A3RescaledHolderEquation
import A3CriticalL4
import A3QuantitativeLocalC0

noncomputable section
namespace KWActualC0Rescale
open KWTargetPerturbation KWTargetEnergy KWAlignedAugmentedSource
open KWA1Operator KWA2QuadraticAlgebra KWA3ConstantPrincipalRows
open KWA3EuclideanCoordinates KWA3HeightForcingLp KWA3HeightSourceRescale
open KWA3CriticalGeometry KWA3CriticalL4 KWA3RescaledHolderJets
open KWA3RescaledHolderEquation KWA3QuantitativeLocalC0
open MeasureTheory Set
open scoped ContDiff ENNReal

/-- The existing maximum-component norm is bounded by the full physical
Euclidean norm, with no discarded connection or Higgs component. -/
theorem state_norm_le_euclidean (v : State) : ‖v‖ ≤ ‖euclideanState v‖ := by
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro k
    exact PiLp.norm_apply_le (euclideanState v) (true,i,k)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro k
    exact PiLp.norm_apply_le (euclideanState v) (false,i,k)

theorem normalized_point_mem (p z : Point) (hp : p ∈ halfSpace)
    (hz : z ∈ normalizedBall) :
    p+(p 3) • z ∈ euclideanBall p (p 3/4) := by
  rw [← dilationTranslation_image p (p 3) hp]
  exact ⟨z,hz,rfl⟩

/-- The original smooth nonlinear equation yields the literal normalized
eight-row equation. Its forcing is exactly negative height squared. -/
theorem normalized_equation (B v : Correction) (hB : SmoothCorrection B)
    (hv : SmoothCorrection v) (p : Point) (hp : p ∈ halfSpace)
    (he : ∀ q ∈ euclideanBall p (p 3/4), augmentedSource B v q=0)
    (z : Point) (hz : z ∈ normalizedBall) :
    physicalLinear 0 (rescaleCorrection p v) z =
      rescaledForcing p (physicalForcing B) z -
      ((p 3) • physicalCoefficient B (p+(p 3) • z))
        (correctionValue (rescaleCorrection p v) z) -
      bilinear (correctionValue (rescaleCorrection p v) z)
        (correctionValue (rescaleCorrection p v) z) := by
  have hopen : IsOpen halfSpace := isOpen_lt continuous_const (continuous_apply 3)
  have hq := (rescaled_height_bounds p z hp hz).1
  apply rescaled_solved
  · exact ((hB _ hq).differentiableWithinAt (by simp)).differentiableAt
      (hopen.mem_nhds hq)
  · exact ((hv _ hq).differentiableWithinAt (by simp)).differentiableAt
      (hopen.mem_nhds hq)
  · exact he _ (normalized_point_mem p z hp hz)

/-- A finite pointwise estimate obtained from the exact normalized equation.
Only the value of the coefficient is bounded; no derivative of that coefficient
and no pointwise forcing bound enters. -/
theorem normalized_principal_bound (B v : Correction) (hB : SmoothCorrection B)
    (hv : SmoothCorrection v) (p : Point) (hp : p ∈ halfSpace)
    (he : ∀ q ∈ euclideanBall p (p 3/4), augmentedSource B v q=0)
    (M : ℝ) (hM : 0 ≤ M)
    (hc : ∀ z ∈ normalizedBall,
      ‖(p 3) • physicalCoefficient B (p+(p 3) • z)‖ ≤ M)
    (z : Point) (hz : z ∈ normalizedBall) :
    ‖physicalLinear 0 (rescaleCorrection p v) z‖ ≤
      M * ‖euclideanState (correctionValue (rescaleCorrection p v) z)‖ +
      ‖bilinear‖ * ‖euclideanState (correctionValue (rescaleCorrection p v) z)‖^2 +
      ‖rescaledForcing p (physicalForcing B) z‖ := by
  let u := correctionValue (rescaleCorrection p v) z
  have hu := state_norm_le_euclidean u
  have hl := (((p 3) • physicalCoefficient B (p+(p 3) • z)).le_opNorm u).trans
    (mul_le_mul (hc z hz) hu (norm_nonneg _) hM)
  have hq := (bilinear_bound u u).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (norm_nonneg bilinear)) hu
      (norm_nonneg _) (mul_nonneg (norm_nonneg bilinear) (norm_nonneg _)))
  rw [normalized_equation B v hB hv p hp he z hz]
  calc
    _ ≤ (‖rescaledForcing p (physicalForcing B) z‖ +
        ‖((p 3) • physicalCoefficient B (p+(p 3) • z)) u‖) +
        ‖bilinear u u‖ :=
      (norm_sub_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
    _ ≤ (‖rescaledForcing p (physicalForcing B) z‖ + M*‖euclideanState u‖) +
        ‖bilinear‖*‖euclideanState u‖*‖euclideanState u‖ :=
      add_le_add (add_le_add_left hl _) hq
    _ = _ := by ring

end KWActualC0Rescale
