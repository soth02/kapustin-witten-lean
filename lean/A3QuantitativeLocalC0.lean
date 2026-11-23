import A3HeightActualForcingLp
import A3HeightWeightedForcing
import A3SmoothPointwiseEquations
import A3UniformHeightBall

/-! The classical quantitative local estimate is an EXPLICIT HYPOTHESIS.
The fixed physical D and Q are the exact071 constant-principal decomposition
of the eight augmented rows, including the separate affine gauge. This file
proves no elliptic estimate or smooth representative existence. -/
noncomputable section
namespace KWA3QuantitativeLocalC0
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWAlignedAugmentedSource KWA3ConstantPrincipalRows KWA3EuclideanCoordinates
open KWA3HeightForcingLp MeasureTheory Set
open scoped ENNReal

def localL4 (v : Correction) (p : Point) : ℝ≥0∞ :=
  eLpNorm (euclideanState ∘ correctionValue v) 4
    (halfSpaceMeasure.restrict (euclideanBall p (p 3/4)))

def forcingLp (B : Correction) (p : Point) (r : ℝ≥0∞) : ℝ≥0∞ :=
  eLpNorm (rescaledForcing p (physicalForcing B)) r normalizedMeasure

def localSize (B v : Correction) (p : Point) : ℝ :=
  (localL4 v p).toReal + (forcingLp B p 3).toReal + (forcingLp B p 6).toReal

/-- The coefficient is read on the actual parameterized height ball;
rescaledForcing is the literal negative h-squared source, not the residual
with reversed sign. No target weights or boundary conclusions occur here. -/
def ClassicalLocalC0 : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∃ eta : ℝ, 0 < eta ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ B v : Correction, SmoothCorrection B → SmoothCorrection v →
    ∀ p ∈ halfSpace,
      (∀ q ∈ euclideanBall p (p 3/4), augmentedSource B v q=0) →
      (∀ z ∈ normalizedBall,
        ‖p 3 • physicalCoefficient B (p+(p 3) • z)‖ ≤ M) →
      MemLp (euclideanState ∘ correctionValue v) 4
        (halfSpaceMeasure.restrict (euclideanBall p (p 3/4))) →
      MemLp (rescaledForcing p (physicalForcing B)) 3 normalizedMeasure →
      MemLp (rescaledForcing p (physicalForcing B)) 6 normalizedMeasure →
      (localL4 v p).toReal ≤ eta →
      p 3 * ‖euclideanState (correctionValue v p)‖ ≤
        C * (localSize B v p + (localSize B v p)^2)

theorem localSize_nonneg (B v : Correction) (p : Point) :
    0 ≤ localSize B v p := by unfold localSize; positivity

end KWA3QuantitativeLocalC0
