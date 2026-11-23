import Kernel161

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace PoissonTail165
open PoissonC161

theorem separation (xi x : E) (delta : ℝ) (w : S)
    (hx : dist x xi < delta / 2) (hw : delta ≤ dist (w : E) xi) :
    delta / 2 ≤ dist x (w : E) := by
  have ht := dist_triangle (w : E) x xi
  rw [dist_comm (w : E) x] at ht
  linarith

theorem area_finite : IsFiniteMeasure area := by
  unfold area
  infer_instance

end PoissonTail165
