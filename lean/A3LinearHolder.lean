import A3QuantitativeLocalC0

noncomputable section
namespace KWA3LinearHolder
open KWTargetPerturbation KWAlignedAugmentedSource KWA1Operator
open KWA3EuclideanCoordinates KWA3HeightForcingLp Set
open scoped ContDiff

def innerBall : Set Point := euclideanBall 0 (1/8)

/-- Explicit imported LINEAR interior estimate for the fixed actual eight-row
constant-principal operator D=physicalLinear 0. It has no KW background,
singular domain, inverse, weighted conclusion or boundary premise. The balls
are Euclidean; the coordinate fiber/difference norms are the existing finite
pi norms. Equivalence with Euclidean norms only changes the fixed constant.
The classical justification is W1,6 plus Morrey in dimension four; that
analytic estimate itself is not proved by this definition. -/
def ClassicalLinearHolder : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ U : Correction,
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (correctionValue U) normalizedBall →
    ∀ A F : ℝ, 0 ≤ A → 0 ≤ F →
    (∀ z ∈ normalizedBall, ‖correctionValue U z‖ ≤ A) →
    (∀ z ∈ normalizedBall, ‖physicalLinear 0 U z‖ ≤ F) →
    ∀ z ∈ innerBall, ∀ z' ∈ innerBall,
      ‖correctionValue U z-correctionValue U z'‖ ≤
        C*(A+F)*(dist z z')^(1/3 : ℝ)

end KWA3LinearHolder
