import IndependentRadiusDerivatives
import GeneralEndpointIdentities

noncomputable section
namespace KWGeneralStructuralJet
open KWIndependentRadiusDerivatives KWPolarizedWeight KWIntervalVariance
open KWMovingEndpointDerivative KWShiftProductDerivative KWGeneralEndpointIdentities
open MeasureTheory Set
open scoped BigOperators

theorem amplitude_eq_moving (radii : List ℝ) (y : ℝ) :
    amplitude radii y = movingAverage (productWeight radii 1) y := by
  have he : (fun t => productWeight radii 1 (t*y)) = productWeight radii y := by
    funext t
    simp [productWeight]
  have h := intervalIntegral.smul_integral_comp_mul_right
    (a := (-1:ℝ)) (b := (1:ℝ)) (productWeight radii 1) y
  simp only [smul_eq_mul, neg_one_mul, one_mul, he] at h
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc] at h
  unfold amplitude intervalMeasure movingAverage
  rw [← h]
  ring

theorem sum_firstRadius_integral (radii : List ℝ) (y : ℝ) :
    (∑ i : Fin radii.length, firstRadius radii y i) =
      (1/2:ℝ) * ∫ s in -y..y, shiftSlope radii s := by
  simp_rw [firstRadius_eq, amplitude_eq_moving, movingAverage]
  rw [← Finset.mul_sum]
  congr 1
  rw [← intervalIntegral.integral_finset_sum
    (f := fun (i : Fin radii.length) s => productWeight (radii.eraseIdx i.val) 1 s)
    (fun (i : Fin radii.length) _ => (productWeight_continuous (radii.eraseIdx i.val) 1).intervalIntegrable (-y) y)]
  congr 1
  funext s
  exact sumEraseProduct_eq radii s

theorem sum_firstRadius_endpoint (radii : List ℝ) (y : ℝ) :
    (∑ i : Fin radii.length, firstRadius radii y i) =
      (productWeight radii 1 y - productWeight radii 1 (-y))/2 := by
  rw [sum_firstRadius_integral, integral_shiftSlope]
  ring

theorem height_derivative_endpoint (radii : List ℝ) (y : ℝ) :
    deriv (amplitude radii) y = (productWeight radii 1 y + productWeight radii 1 (-y))/2 := by
  have he : amplitude radii = movingAverage (productWeight radii 1) := funext (amplitude_eq_moving radii)
  rw [he, deriv_movingAverage _ (productWeight_continuous radii 1)]

theorem endpoint_jet_identity (radii : List ℝ) (y : ℝ) :
    (deriv (amplitude radii) y)^2 - (∑ i : Fin radii.length, firstRadius radii y i)^2 =
      (radii.map (fun r => r^2-y^2)).prod := by
  rw [height_derivative_endpoint, sum_firstRadius_endpoint]
  exact endpoint_square_identity radii y

theorem weighted_firstRadius_integral (radii : List ℝ) (y : ℝ) :
    (∑ i : Fin radii.length, radii[i.val] * firstRadius radii y i) =
      (1/2:ℝ) * ∫ s in -y..y,
        (radii.length:ℝ)*productWeight radii 1 s - s*shiftSlope radii s := by
  simp_rw [firstRadius_eq, amplitude_eq_moving, movingAverage]
  have he : (∑ i : Fin radii.length, radii[i.val] * ((1/2:ℝ)*∫s in -y..y,
      productWeight (radii.eraseIdx i.val) 1 s)) =
      (1/2:ℝ)*∑ i : Fin radii.length, ∫s in -y..y,
        radii[i.val] * productWeight (radii.eraseIdx i.val) 1 s := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [he]
  congr 1
  rw [← intervalIntegral.integral_finset_sum
    (f := fun (i : Fin radii.length) s => radii[i.val] * productWeight (radii.eraseIdx i.val) 1 s)
    (fun (i : Fin radii.length) _ =>
      ((continuous_const : Continuous (fun _ : ℝ => radii[i.val])).mul
        (productWeight_continuous (radii.eraseIdx i.val) 1)).intervalIntegrable (-y) y)]
  congr 1
  funext s
  exact weighted_erasure_identity radii s

/-- Euler's identity with actual independent-radius and height derivatives. -/
theorem euler_identity (radii : List ℝ) (y : ℝ) :
    (∑ i : Fin radii.length, radii[i.val]*firstRadius radii y i) +
      y*deriv (amplitude radii) y = ((radii.length:ℝ)+1)*amplitude radii y := by
  rw [weighted_firstRadius_integral, euler_integral_identity]
  have he : amplitude radii = movingAverage (productWeight radii 1) := funext (amplitude_eq_moving radii)
  rw [he]
  ring

end KWGeneralStructuralJet
