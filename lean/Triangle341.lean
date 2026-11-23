import Prefix340

set_option autoImplicit false
noncomputable section
namespace HRKTriangle341
open MeasureTheory HRKFiniteRank314

/-- The three points have the unchanged restricted-L2 type. -/
theorem three_point (R : ℝ) (f g y : Lp F 2 (mu R)) :
    ‖f - y‖ ≤ ‖f - g‖ + ‖g - y‖ := by
  have hdecomp : f - y = (f - g) + (g - y) := by abel
  rw [hdecomp]
  exact norm_add_le (f - g) (g - y)

end HRKTriangle341
