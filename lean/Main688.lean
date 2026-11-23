import Leaves659
set_option autoImplicit false
open KWCoordinateLaplacian KWScalarEnd124
namespace KWHBarUY688
theorem l1a_uy : ∀ (x w y : ℝ), 0 < y →
  HasDerivAt (fun t => u2 x w t)
    ((x^2+w^2+4*y^2)/(y*(x^2+w^2)+4*y^3/3)) y ∧
  HasDerivAt (fun t => (x^2+w^2+4*t^2)/(t*(x^2+w^2)+4*t^3/3))
    ((8*y*(y*(x^2+w^2)+4*y^3/3)-(x^2+w^2+4*y^2)^2) /
      (y*(x^2+w^2)+4*y^3/3)^2) y := by
  intro x w y hy
  have hpos : 0 < y * (x ^ 2 + w ^ 2) + 4 * y ^ 3 / 3 := by positivity
  have hc : HasDerivAt (fun t : ℝ => t * (x ^ 2 + w ^ 2) + 4 * t ^ 3 / 3)
      (x ^ 2 + w ^ 2 + 4 * y ^ 2) y := by
    convert ((hasDerivAt_id y).mul_const (x ^ 2 + w ^ 2)).add
      ((((hasDerivAt_id y).pow 3).const_mul 4).div_const 3) using 1 <;> simp only [id_eq] <;> ring
  have hn : HasDerivAt (fun t : ℝ => x ^ 2 + w ^ 2 + 4 * t ^ 2) (8 * y) y := by
    convert (((hasDerivAt_id y).pow 2).const_mul 4).const_add (x ^ 2 + w ^ 2)
      using 1 <;> simp only [id_eq] <;> ring
  constructor
  · exact hc.log (ne_of_gt hpos)
  · convert hn.div hc (ne_of_gt hpos) using 1 <;> ring
end KWHBarUY688
