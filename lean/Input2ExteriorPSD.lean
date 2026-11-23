import Input2ExteriorMinor1
import Input2ExteriorMinor2
import Input2ExteriorMinor3
import Input2ExteriorMinor4

noncomputable section
open scoped BigOperators
namespace Input2ExteriorModes

/-- Positivity for all real exterior parameters of the physically unshifted completion. -/
theorem exterior_psd (x k : ℝ) (hx : 0 < x) (hy : x < 1) (hk : k ≤ -1 ∨ 2 ≤ k)
    (y : Fin 4 → ℝ) : 0 ≤ ∑ i, ∑ j, Input2L4Pos2605.raw x k i j * y i * y j := by
  have hnum := Input2L4Sylvester604.sylvester4_psd (numerator x k) (numerator_symmetric x k)
    (exterior_minor1 x k hx hy hk) (exterior_minor2 x k hx hy hk)
    (exterior_minor3 x k hx hy hk) (exterior_minor4 x k hx hy hk).le y
  let c := 32*x*(1-x)
  have hc : 0 < c := mul_pos (mul_pos (by norm_num) hx) (sub_pos.mpr hy)
  apply (nonneg_of_mul_nonneg_right (a := c) ?_ hc)
  convert hnum using 1
  simp only [Finset.mul_sum, numerator_eq x k hx hy, c, mul_assoc]

end Input2ExteriorModes
