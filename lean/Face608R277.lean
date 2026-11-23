import Support608R277
import Controls608R277
set_option autoImplicit false
namespace KWHx608
open MeasureTheory KWSzaHtail258 KWSeamm280
theorem action_face_zero (d : KWTargetApproximation.Data) (v : X3 → CValue)
    (hv : Test603 v) (x : X3) (hx : x 2 ≤ 0) : action603 d v x = 0 := by
  apply action_zero_off_support
  intro hm
  exact (not_lt_of_ge hx) (hv.2.2 hm)
theorem d5_zero_by_export (d : KWTargetApproximation.Data) :
    MemLp (action603 d 0) 2 muX :=
  d5_of_continuous d 0 test_zero603 (continuity_zero d)
end KWHx608
