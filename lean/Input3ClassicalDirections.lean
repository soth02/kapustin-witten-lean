import Input3SmoothPhysical
import Input3FullWeakPDE

open MeasureTheory Set Input3SmoothPeriodicTests Input3PeriodicCubeFTC
open GmOffDiagSym159 Input3ModeJump Input3TangentialDerivative
open scoped ContDiff BigOperators Interval Matrix
set_option autoImplicit false
noncomputable section
namespace Input3SmoothPhysical

theorem line_deriv (F : Family) (hF : ContDiff ℝ ∞ F) (y : ℝ) (r : Space) (j : Fin 3) :
    deriv (fun t : ℝ => F (y,line r j t)) 0 = jointPD j F (y,r) := by
  let v : Space := Pi.single j 1
  have hv (t : ℝ) : t • v = Pi.single j t := by
    ext i
    by_cases h : i = j <;> simp [v, Pi.single_apply, h, eq_comm]
  have hu : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const v
  have hu' : HasDerivAt (fun t : ℝ => Pi.single j t) v 0 := by simpa only [hv] using hu
  have hl' : HasDerivAt (line r j) v 0 := hu'.const_add r
  have h := ((smooth_slice hF y).differentiable (by simp) (line r j 0)).hasFDerivAt.comp_hasDerivAt 0 hl'
  simpa [v,line,← pd_slice hF j y r,pd] using h.deriv

theorem tangent_read (F : Family) (hF : ContDiff ℝ ∞ F)
    (hP : ∀ y, Periodic (fun r => F (y,r))) (j : Fin 3) (s : ℝ) (k l : Fin 24) :
    Input3FullWeak.tangentRead (profiles F) j s k l = (fun y => read 0 (jointPD j F) y s k l) := by
  funext y
  unfold Input3FullWeak.tangentRead read
  simp_rw [reconstruct F hF hP, line_deriv F hF]

theorem periodic_joint (j : Fin 3) (F : Family) (hF : ContDiff ℝ ∞ F)
    (hP : ∀ y, Periodic (fun r => F (y,r))) : ∀ y, Periodic (fun r => jointPD j F (y,r)) := by
  intro y
  simpa only [← pd_slice hF] using periodic_partial j (smooth_slice hF y) (hP y)

end Input3SmoothPhysical
