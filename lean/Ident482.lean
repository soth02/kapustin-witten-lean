import Geometry454
import Ball459
set_option autoImplicit false
noncomputable section
namespace KWIdent482
open KWCoordinateLaplacian KWNamed454 KWP7Ball459
noncomputable def coords : Space →L[ℝ] Point :=
  (EuclideanSpace.proj 0).prod ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2))
theorem coords_vec (q : Point) : coords (vec q) = q := by rfl
theorem vec_coords (x : Space) : vec (coords x) = x := by
  ext i; fin_cases i <;> rfl
end KWIdent482
