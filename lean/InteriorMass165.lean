import Kernel161

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace InteriorMass165
open PoissonC161

theorem denominator_separation (x : E) (w : S) :
    1 - ‖x‖ ≤ ‖x - (w : E)‖ := by
  have hw : ‖(w : E)‖ = 1 := by simpa using w.property
  simpa only [hw, norm_sub_rev] using norm_sub_norm_le (w : E) x

theorem denominator_pos (x : E) (hx : ‖x‖ < 1) (w : S) :
    0 < ‖x - (w : E)‖ :=
  lt_of_lt_of_le (sub_pos.mpr hx) (denominator_separation x w)

theorem kernel_continuous (x : E) (hx : ‖x‖ < 1) :
    Continuous (areaKernel x) := by
  unfold areaKernel
  apply Continuous.div continuous_const
    (continuous_const.mul ((continuous_const.sub continuous_subtype_val).norm.pow 3))
  intro w
  exact ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (pow_pos (denominator_pos x hx w) 3))

theorem kernel_integrable (x : E) (hx : ‖x‖ < 1) :
    Integrable (areaKernel x) area := by
  haveI : IsFiniteMeasure area := by unfold area; infer_instance
  exact (kernel_continuous x hx).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end InteriorMass165
