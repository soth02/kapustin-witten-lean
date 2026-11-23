import Pos2Low
import Input2L4Sylvester604

noncomputable section
open scoped BigOperators
namespace Input2ExteriorModes

noncomputable def numerator (x k : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![-2*(-16*k^2*x + 48*k*x^2 + 16*k*x - 17*x^2 - 11*x - 36), -32*x*(x - 1)^2, 16*x*(x - 1)*(2*k*x - x - 2), -32*x*(x - 1)^2],
    ![-32*x*(x - 1)^2, (x - 1)*(-16*k^2*x + 16*k*x^2 + 16*k*x - 33*x^2 + 53*x - 36), -32*x*(x - 1)^2*(x + 1), 8*x^2*(2*k - 1)*(x - 1)],
    ![16*x*(x - 1)*(2*k*x - x - 2), -32*x*(x - 1)^2*(x + 1), 2*x*(x - 1)*(-16*k^2*x + 16*k*x^2 + 16*k*x - 33*x^2 + 85*x - 68), -32*x*(x - 1)^2*(x + 2)],
    ![-32*x*(x - 1)^2, 8*x^2*(2*k - 1)*(x - 1), -32*x*(x - 1)^2*(x + 2), x*(16*k^2*x + 16*k*x^2 - 16*k*x + 17*x^2 - 53*x + 36)]]

set_option maxHeartbeats 1200000 in
theorem numerator_eq (x k : ℝ) (hx : 0 < x) (hy : x < 1) (i j : Fin 4) :
    numerator x k i j = (32*x*(1-x))*Input2L4Pos2605.raw x k i j := by
  have hn : x-1 ≠ 0 := ne_of_lt (sub_neg.mpr hy)
  fin_cases i <;> fin_cases j <;>
    simp only [numerator, Input2L4Pos2605.raw, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;>
    field_simp [ne_of_gt hx, hn] <;> ring

theorem numerator_symmetric (x k : ℝ) (i j : Fin 4) :
    numerator x k i j = numerator x k j i := by
  fin_cases i <;> fin_cases j <;> rfl

end Input2ExteriorModes
