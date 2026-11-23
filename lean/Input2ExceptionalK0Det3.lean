import Input2ExceptionalMatrixK0
import Input2ExceptionalK0Minor3

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
open Input2IntervalPolynomial Input2ExceptionalMinors
namespace Input2ExceptionalMatrixK0

private noncomputable def factorCoefficients : List ℤ := [4, 0, 16, 0, 24, 0, 16, 0, 4]

private theorem factor_pos (t : ℝ) (ht : 0<t) (_hh : t<1) : 0 < value t factorCoefficients := by
  have h : value t factorCoefficients = 4*(1+t^2)^4 := by
    simp only [factorCoefficients,value,Int.cast_ofNat,Int.cast_zero,Int.cast_neg,Int.cast_one]
    ring
  rw [h]
  clear _hh
  positivity

theorem det3_positive (t : ℝ) (ht : 0<t) (hh : t<1) :
    0 < Input2ExteriorModes.minor3 (matrix t) := by
  have e := Formula.identity (expr3 table) (.times (.lit factorCoefficients) (.lit Input2ExceptionalK0Minor3.coefficients))
    158456325028528675187087900672 (by decide) (by decide) t
  rw [eval3] at e
  change Input2ExteriorModes.minor3 (matrix t) = value t factorCoefficients * value t Input2ExceptionalK0Minor3.coefficients at e
  rw [e]
  exact mul_pos (factor_pos t ht hh) (Input2ExceptionalK0Minor3.numerator_positive t ht.le hh)

end Input2ExceptionalMatrixK0
