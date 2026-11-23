import EndpointSecondDerivative
import Mathlib.Tactic.Ring

/-! Endpoint identities for every finite list of fixed independent radii.
The shift derivatives and integrals below are actual derivatives and integrals.
No spatial derivative of a physical radius is taken in this file. -/
noncomputable section
open MeasureTheory
namespace KWGeneralEndpointIdentities
open KWPolarizedWeight KWShiftProductDerivative KWMovingEndpointDerivative
open KWEndpointSecondDerivative

theorem endpoint_product (radii : List ℝ) (y : ℝ) :
    productWeight radii 1 y * productWeight radii 1 (-y) =
      (radii.map (fun r => r^2-y^2)).prod := by
  induction radii with
  | nil => simp [productWeight]
  | cons r rs ih =>
    simp only [productWeight, List.map_cons, List.prod_cons, mul_one] at *
    calc
      (r+y) * (rs.map (fun r => r+y)).prod *
          ((r+-y) * (rs.map (fun r => r+-y)).prod) =
          (r^2-y^2) * ((rs.map (fun r => r+y)).prod *
            (rs.map (fun r => r+-y)).prod) := by ring
      _ = _ := by rw [ih]

theorem endpoint_square_identity (radii : List ℝ) (y : ℝ) :
    ((productWeight radii 1 y + productWeight radii 1 (-y))/2)^2 -
      ((productWeight radii 1 y - productWeight radii 1 (-y))/2)^2 =
      (radii.map (fun r => r^2-y^2)).prod := by
  calc
    _ = productWeight radii 1 y * productWeight radii 1 (-y) := by ring
    _ = _ := endpoint_product radii y

theorem shiftSlope_continuous (radii : List ℝ) : Continuous (shiftSlope radii) := by
  induction radii with
  | nil => simpa [shiftSlope] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  | cons r rs ih =>
    exact (productWeight_continuous rs 1).add
      ((continuous_const.add continuous_id).mul ih)

theorem integral_shiftSlope (radii : List ℝ) (y : ℝ) :
    (∫ s in -y..y, shiftSlope radii s) =
      productWeight radii 1 y - productWeight radii 1 (-y) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_shiftProduct radii s)
    ((shiftSlope_continuous radii).intervalIntegrable _ _)

/-- The endpoint identity with actual derivatives and an actual integral. -/
theorem derivative_integral_square_identity (radii : List ℝ) (y : ℝ) :
    (deriv (movingAverage (productWeight radii 1)) y)^2 -
      ((1/2 : ℝ) * ∫ s in -y..y, deriv (productWeight radii 1) s)^2 =
      (radii.map (fun r => r^2-y^2)).prod := by
  simp_rw [deriv_shiftProduct]
  rw [deriv_movingAverage _ (productWeight_continuous radii 1), integral_shiftSlope]
  convert endpoint_square_identity radii y using 1
  ring

def secondShiftSlope : List ℝ → ℝ → ℝ
  | [], _ => 0
  | r::rs, s => 2*shiftSlope rs s + (r+s)*secondShiftSlope rs s

theorem hasDerivAt_shiftSlope (radii : List ℝ) (s : ℝ) :
    HasDerivAt (shiftSlope radii) (secondShiftSlope radii s) s := by
  induction radii with
  | nil => simpa [shiftSlope, secondShiftSlope] using (hasDerivAt_const s (0:ℝ))
  | cons r rs ih =>
    have hd := (hasDerivAt_shiftProduct rs s).add
      (((hasDerivAt_const s r).add (hasDerivAt_id s)).mul ih)
    convert hd using 1
    dsimp only [secondShiftSlope, zero_add, one_mul, id_eq]
    ring

theorem secondShiftSlope_continuous (radii : List ℝ) : Continuous (secondShiftSlope radii) := by
  induction radii with
  | nil => simpa [secondShiftSlope] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  | cons r rs ih =>
    exact (continuous_const.mul (shiftSlope_continuous rs)).add
      ((continuous_const.add continuous_id).mul ih)

theorem integral_secondShiftSlope (radii : List ℝ) (y : ℝ) :
    (∫ s in -y..y, secondShiftSlope radii s) = shiftSlope radii y - shiftSlope radii (-y) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_shiftSlope radii s)
    ((secondShiftSlope_continuous radii).intervalIntegrable _ _)

/-- The actual fixed-radii endpoint second derivative is the integrated second shift derivative. -/
theorem second_derivative_integral_identity (radii : List ℝ) (y : ℝ) :
    deriv (deriv (movingAverage (productWeight radii 1))) y =
      (1/2 : ℝ) * ∫ s in -y..y, deriv (deriv (productWeight radii 1)) s := by
  have he : deriv (productWeight radii 1) = shiftSlope radii := funext (deriv_shiftProduct radii)
  rw [he]
  simp_rw [(hasDerivAt_shiftSlope radii _).deriv]
  rw [integral_secondShiftSlope, deriv_deriv_fixed_radii]
  ring

/-- Integration by parts, derived from the actual derivative of `s * G s`.
The formula respects the orientation of the interval for every real `y`. -/
theorem integral_mul_shiftSlope (radii : List ℝ) (y : ℝ) :
    (∫ s in -y..y, s * shiftSlope radii s) =
      y * (productWeight radii 1 y + productWeight radii 1 (-y)) -
        ∫ s in -y..y, productWeight radii 1 s := by
  have hd : ∀ s : ℝ, HasDerivAt (fun z => z * productWeight radii 1 z)
      (productWeight radii 1 s + s * shiftSlope radii s) s := by
    intro s
    simpa only [one_mul, id_eq] using (hasDerivAt_id s).mul (hasDerivAt_shiftProduct radii s)
  have hiG : IntervalIntegrable (productWeight radii 1) volume (-y) y := (productWeight_continuous radii 1).intervalIntegrable (-y) y
  have hiS : IntervalIntegrable (fun s : ℝ => s * shiftSlope radii s) volume (-y) y := (continuous_id.mul (shiftSlope_continuous radii)).intervalIntegrable (-y) y
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hiG.add hiS)
  rw [intervalIntegral.integral_add hiG hiS] at he
  linarith

/-- Integral Euler kernel identity. Connecting the kernel to the sum of actual
radius partials is a separate finite-list identity. -/
theorem euler_integral_identity (radii : List ℝ) (y : ℝ) :
    (1/2 : ℝ) * (∫ s in -y..y,
      (radii.length : ℝ) * productWeight radii 1 s - s * shiftSlope radii s) =
    ((radii.length : ℝ)+1) * movingAverage (productWeight radii 1) y -
      y * deriv (movingAverage (productWeight radii 1)) y := by
  have hiG : IntervalIntegrable (productWeight radii 1) volume (-y) y := (productWeight_continuous radii 1).intervalIntegrable (-y) y
  have hiS : IntervalIntegrable (fun s : ℝ => s * shiftSlope radii s) volume (-y) y := (continuous_id.mul (shiftSlope_continuous radii)).intervalIntegrable (-y) y
  rw [intervalIntegral.integral_sub (hiG.const_mul _) hiS,
    intervalIntegral.integral_const_mul, integral_mul_shiftSlope,
    deriv_movingAverage _ (productWeight_continuous radii 1)]
  unfold movingAverage
  ring

#print axioms endpoint_square_identity
#print axioms derivative_integral_square_identity
#print axioms second_derivative_integral_identity
#print axioms euler_integral_identity
end KWGeneralEndpointIdentities
