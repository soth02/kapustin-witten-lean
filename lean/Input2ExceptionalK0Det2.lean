import Input2ExceptionalMatrixK0
import Input2ExceptionalK0Minor2

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
open Input2IntervalPolynomial Input2ExceptionalMinors
namespace Input2ExceptionalMatrixK0

private noncomputable def factorCoefficients : List ℤ := [2, 0, 8, 0, 12, 0, 8, 0, 2]

private theorem factor_pos (t : ℝ) (ht : 0<t) (_hh : t<1) : 0 < value t factorCoefficients := by
  have h : value t factorCoefficients = 2*(1+t^2)^4 := by
    simp only [factorCoefficients,value,Int.cast_ofNat,Int.cast_zero,Int.cast_neg,Int.cast_one]
    ring
  rw [h]
  clear _hh
  positivity

theorem det2_positive (t : ℝ) (ht : 0<t) (hh : t<1) :
    0 < Input2ExteriorModes.minor2 (matrix t) := by
  have e := Formula.identity (expr2 table) (.times (.lit factorCoefficients) (.lit Input2ExceptionalK0Minor2.coefficients))
    18446744073709551616 (by decide) (by decide) t
  rw [eval2] at e
  change Input2ExteriorModes.minor2 (matrix t) = value t factorCoefficients * value t Input2ExceptionalK0Minor2.coefficients at e
  rw [e]
  exact mul_pos (factor_pos t ht hh) (Input2ExceptionalK0Minor2.numerator_positive t ht.le hh)

end Input2ExceptionalMatrixK0
