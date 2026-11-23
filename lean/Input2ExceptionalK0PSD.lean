import Input2ExceptionalK0Det1
import Input2ExceptionalK0Det2
import Input2ExceptionalK0Det3
import Input2ExceptionalK0Det4

open scoped BigOperators
namespace Input2ExceptionalMatrixK0

theorem psd (t : ℝ) (ht : 0<t) (hh : t<1) (y : Fin 4 → ℝ) :
    0 ≤ ∑ i, ∑ j, matrix t i j * y i * y j :=
  Input2L4Sylvester604.sylvester4_psd (matrix t) (symmetric t) (det1_positive t ht hh)
    (det2_positive t ht hh) (det3_positive t ht hh) (det4_positive t ht hh).le y

end Input2ExceptionalMatrixK0
