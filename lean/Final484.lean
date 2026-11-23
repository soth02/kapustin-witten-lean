import Frame484
import Slices484
import Controls484
set_option autoImplicit false
open KWCoordinateLaplacian KWEnergyStepC3AK083N361
namespace KWKnotFrame484Closed
 theorem knotFrameEq : KWP6Knot478.KnotFrameEq :=
  KWKnotFrame484.knotFrameEq_of_model KWKnotFrame484.model_laplacian
 theorem p6Knot_all_uncond : ∀ d, KWNamed454.P6Knot d :=
  KWP6Knot478.p6Knot_all knotFrameEq
-- Actual totalized coordinate Laplacian, rather than merely its rational formula.
 theorem model_nonzero_actual :
    laplacian (fun p : Point => Real.log (2*(1:ℝ)*p.2.2*Rp (-1) p)) (1,0,1) = -(4/5:ℝ) := by
  rw [KWKnotFrame484.model_laplacian 1 (-1) (by norm_num) (1,0,1) (by norm_num),
    KWKnotFrame484.radius_sq]
  norm_num
 theorem model_actual_ne_zero :
    laplacian (fun p : Point => Real.log (2*(1:ℝ)*p.2.2*Rp (-1) p)) (1,0,1) ≠ 0 := by
  rw [model_nonzero_actual]
  norm_num
 theorem dropped_term_actual_false :
    ¬ (laplacian (fun p : Point => Real.log (2*(1:ℝ)*p.2.2*Rp (-1) p)) (1,0,1) = -(1:ℝ)) := by
  rw [model_nonzero_actual]
  norm_num
end KWKnotFrame484Closed
