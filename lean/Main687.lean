import Leaves659
set_option autoImplicit false
open KWCoordinateLaplacian KWScalarEnd124
namespace KWHBarUX687

theorem polynomial_pos (x w y : ℝ) (hy : 0 < y) :
    0 < y*(x^2+w^2)+4*y^3/3 := by
  positivity

theorem polynomial_deriv (x w y : ℝ) :
    HasDerivAt (fun t : ℝ => y*(t^2+w^2)+4*y^3/3) (2*x*y) x := by
  convert ((((hasDerivAt_id x).pow 2).add_const (w^2)).const_mul y).add_const
    (4*y^3/3) using 1 <;> simp only [id_eq] <;> ring

-- BEGIN UX
theorem l1a_ux : ∀ (x w y : ℝ), 0 < y →
  HasDerivAt (fun t => u2 t w y)
    (2*x*y / (y*(x^2+w^2)+4*y^3/3)) x ∧
  HasDerivAt (fun t => 2*t*y / (y*(t^2+w^2)+4*y^3/3))
    ((2*y*(y*(x^2+w^2)+4*y^3/3)-(2*x*y)^2) /
      (y*(x^2+w^2)+4*y^3/3)^2) x := by
  intro x w y hy
  have hn : y*(x^2+w^2)+4*y^3/3 ≠ 0 := ne_of_gt (polynomial_pos x w y hy)
  have hf := polynomial_deriv x w y
  constructor
  · exact hf.log hn
  · have hg : HasDerivAt (fun t : ℝ => 2*t*y) (2*y) x := by
      convert ((hasDerivAt_id x).const_mul 2).mul_const y using 1
      ring
    convert hg.div hf hn using 1
    ring
-- END UX

theorem u2_swap (x w y : ℝ) : u2 x w y = u2 w x y := by
  delta u2
  congr 1
  ring

end KWHBarUX687
