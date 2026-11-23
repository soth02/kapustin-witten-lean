import PolarizedWeight
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

noncomputable section
namespace KWShiftProductDerivative
open KWPolarizedWeight

/-- Derivative of the shifted product, retaining one term per list occurrence. -/
def shiftSlope : List ℝ → ℝ → ℝ
  | [], _ => 0
  | r::rs, s => productWeight rs 1 s + (r+s)*shiftSlope rs s

theorem hasDerivAt_shiftProduct (radii : List ℝ) (s : ℝ) :
    HasDerivAt (productWeight radii 1) (shiftSlope radii s) s := by
  induction radii with
  | nil => simpa [productWeight, shiftSlope] using (hasDerivAt_const s (1:ℝ))
  | cons r rs ih =>
    have he : productWeight (r::rs) 1 = fun z => (r+z)*productWeight rs 1 z := by
      funext z
      simp [productWeight]
    rw [he]
    simpa only [shiftSlope, zero_add, one_mul, id_eq] using
      ((hasDerivAt_const s r).add (hasDerivAt_id s)).mul ih

theorem deriv_shiftProduct (radii : List ℝ) (s : ℝ) :
    deriv (productWeight radii 1) s = shiftSlope radii s :=
  (hasDerivAt_shiftProduct radii s).deriv

end KWShiftProductDerivative
