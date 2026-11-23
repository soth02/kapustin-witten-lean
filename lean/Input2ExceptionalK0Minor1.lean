import Input2PackedPolynomial
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxRecDepth 150000
set_option maxHeartbeats 1200000
namespace Input2ExceptionalK0Minor1
open Input2IntervalPolynomial

noncomputable def coefficients : List ℤ :=
  [140625, 0, 1296375, 0, 6034249, 0, 14703629, 0,
   19650244, 0, 14703629, 0, 6034249, 0, 1296375, 0,
   140625]

private noncomputable def positiveRow0 : List ℤ :=
  [140625, 2390625, 20421375, 115070625, 476841124,
   1538483362, 3995301926, 8515424258, 15049788499, 22129796319,
   27006129392, 27130125656, 22113097888, 14291653984, 7064256000,
   2515032000, 576000000, 64000000]

private theorem cert0 : positive (transform 0 1 1 coefficients).1 = true := by
  exact packed_certificate 0 1 1 549755813888 coefficients positiveRow0
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem cell0 (t : ℝ) (hl : 0 ≤ 1*t) (hh : 1*t < 1) :
    0 < value t coefficients := by
  exact on_cell 0 1 1 coefficients (by decide) cert0 t (by simpa using hl) (by simpa using hh)

theorem numerator_positive (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    0 < value t coefficients := by
  exact cell0 t (by linarith) (by linarith)

end Input2ExceptionalK0Minor1
