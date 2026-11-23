import A3BoundaryDecayWeight
import A3EuclideanCoordinates

noncomputable section
namespace KWA3BoundaryDecayControl
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWA3EuclideanCoordinates Set

/-- Explicit pointwise height bound for a fixed correction, on every compact
physical boundary window. The height threshold may depend on the window.
This is not an energy assumption or a boundary-filter conclusion. -/
def CompactHeightControl (v : Correction) (nu : ℝ) : Prop :=
  ∀ K : Set BoundaryPoint, IsCompact K →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ eta : ℝ, 0 < eta ∧
      ∀ p ∈ halfSpace, boundaryPoint p ∈ K → p 3 < eta →
        p 3 * ‖euclideanState (correctionValue v p)‖ ≤ C * weight nu (p 3)

end KWA3BoundaryDecayControl
