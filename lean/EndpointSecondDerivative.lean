import MovingEndpointDerivative
import ShiftProductDerivative

noncomputable section
namespace KWEndpointSecondDerivative
open KWMovingEndpointDerivative KWShiftProductDerivative KWPolarizedWeight

theorem hasDerivAt_fixed_radius_derivative (radii : List ℝ) (y : ℝ) :
    HasDerivAt (deriv (movingAverage (productWeight radii 1)))
      ((shiftSlope radii y - shiftSlope radii (-y))/2) y := by
  have he : deriv (movingAverage (productWeight radii 1)) =
      fun z => (productWeight radii 1 z + productWeight radii 1 (-z))/2 := by
    funext z
    exact deriv_movingAverage _ (productWeight_continuous radii 1) z
  rw [he]
  have hn := (hasDerivAt_shiftProduct radii (-y)).comp y (hasDerivAt_id y).neg
  have hd := ((hasDerivAt_shiftProduct radii y).add hn).div_const 2
  convert hd using 1
  ring

theorem deriv_deriv_fixed_radii (radii : List ℝ) (y : ℝ) :
    deriv (deriv (movingAverage (productWeight radii 1))) y =
      (shiftSlope radii y - shiftSlope radii (-y))/2 :=
  (hasDerivAt_fixed_radius_derivative radii y).deriv

end KWEndpointSecondDerivative
