import PolarizedWeight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Moving endpoints with the integrand held fixed. These are not physical height
 derivatives when the radii themselves depend on height. -/
noncomputable section
open MeasureTheory
namespace KWMovingEndpointDerivative

def movingAverage (G : ℝ → ℝ) (y : ℝ) : ℝ := (1/2 : ℝ) * ∫ s in -y..y, G s

theorem hasDerivAt_movingAverage (G : ℝ → ℝ) (hG : Continuous G) (y : ℝ) :
    HasDerivAt (movingAverage G) ((G y + G (-y))/2) y := by
  have hp := intervalIntegral.integral_hasDerivAt_right
    (hG.intervalIntegrable 0 y) hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have hm := intervalIntegral.integral_hasDerivAt_left
    (hG.intervalIntegrable (-y) 0) hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have hd := (((hm.comp y (hasDerivAt_id y).neg).add hp).const_mul (1/2 : ℝ))
  have heq : movingAverage G = (fun z => (1/2 : ℝ) *
      ((∫ s in -z..0, G s) + (∫ s in (0 : ℝ)..z, G s))) := by
    funext z
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hG.intervalIntegrable (-z) 0) (hG.intervalIntegrable 0 z)]
    rfl
  rw [heq]
  convert hd using 1
  dsimp only [id_eq]
  ring

theorem deriv_movingAverage (G : ℝ → ℝ) (hG : Continuous G) (y : ℝ) :
    deriv (movingAverage G) y = (G y + G (-y))/2 :=
  (hasDerivAt_movingAverage G hG y).deriv

/-- Independent radii remain fixed while the two integration endpoints vary. -/
theorem hasDerivAt_fixed_radii (radii : List ℝ) (y : ℝ) :
    HasDerivAt (movingAverage (KWPolarizedWeight.productWeight radii 1))
      (((radii.map (fun r => r+y)).prod + (radii.map (fun r => r-y)).prod)/2) y := by
  simpa only [KWPolarizedWeight.productWeight, mul_one, sub_eq_add_neg] using
    hasDerivAt_movingAverage (KWPolarizedWeight.productWeight radii 1)
      (KWPolarizedWeight.productWeight_continuous radii 1) y

#print axioms hasDerivAt_movingAverage
#print axioms deriv_movingAverage
#print axioms hasDerivAt_fixed_radii
end KWMovingEndpointDerivative
