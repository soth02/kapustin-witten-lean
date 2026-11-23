import KerRealOddSixRawRows205
import KerRealEvenSixPolynomialAdapter1226
import KerRealEvenSixDefectSmoothness1227

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealOddSixMuVertical214
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWE3HExt146 KWTargetApproximation
open scoped ContDiff Topology

/-- Derivative of a smooth coefficient along the vertical line through `z`. -/
theorem line_hasDerivAt {g : SpatialPoint → ℝ}
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH) {z : SpatialPoint} (hz : z ∈ spatialH) :
    HasDerivAt (fun t => g (Function.update z 2 t)) (spatialCoordDeriv g z 2) (z 2) := by
  have hd : DifferentiableAt ℝ g z :=
    (hg.contDiffAt (KerRealDefectCalculus1227.spatialH_open.mem_nhds hz)).differentiableAt
      (by simp)
  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq (z 2)
    (hasDerivAt_update z 2 (z 2)) (Function.update_eq_self 2 z).symm
  rw [KerRealDefectCalculus1227.scd_eq_fderiv hd 2]
  exact h

theorem polyP_update (d : Data) (z : SpatialPoint) (t : ℝ) :
    polyP d (Function.update z 2 t) = polyP d z := by
  simp only [polyP]
  rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]

theorem polyQ_update (z : SpatialPoint) (t : ℝ) :
    polyQ (Function.update z 2 t) = polyQ z := by
  simp only [polyQ]
  rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]

theorem mu_vertical214 (d : Data) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH)
    (hP : (polyP d z)^2 + (polyQ z)^2 ≠ 0)
    (hker : Hpt d (decode (proj 4 f)) z = 0) :
    pairDerivative (muQuotient d (oddB f)) 2 z = (weight d z)⁻¹ • oddK f z := by
  obtain ⟨hPr, hPi⟩ := KerRealEvenSixPolynomialAdapter1226.polynomial_adapter1226 d z
  have rows := (KerRealOddSixRawRows205.hpt_eq_zero_iff_residuals_odd6205 d f hf z hz).mp hker
  dsimp only at rows
  rw [hPr, hPi] at rows
  obtain ⟨-, -, e3, e4, -, -, -, -⟩ := rows
  have hB := line_hasDerivAt (KerRealDefectCalculus1227.co_smooth hf 4 0) hz
  have hD := line_hasDerivAt (KerRealDefectCalculus1227.co_smooth hf 4 1) hz
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hne : Real.sqrt 2 * ((polyP d z)^2 + (polyQ z)^2) ≠ 0 := mul_ne_zero hs hP
  set P := polyP d z with hPdef
  set Q := polyQ z with hQdef
  ext k
  fin_cases k
  · change spatialCoordDeriv (fun q => muQuotient d (oddB f) q 0) z 2 =
      (weight d z)⁻¹ * co 4 4 f z
    have hfun : (fun t => (fun q => muQuotient d (oddB f) q 0) (Function.update z 2 t)) =
        fun t => (P * co 4 0 f (Function.update z 2 t) -
          Q * co 4 1 f (Function.update z 2 t)) / (Real.sqrt 2 * (P^2 + Q^2)) := by
      funext t
      change (polyP d (Function.update z 2 t) * co 4 0 f (Function.update z 2 t) -
          polyQ (Function.update z 2 t) * co 4 1 f (Function.update z 2 t)) /
          (Real.sqrt 2 * ((polyP d (Function.update z 2 t))^2 +
            (polyQ (Function.update z 2 t))^2)) = _
      rw [polyP_update, polyQ_update]
    have hder := ((hB.const_mul P).sub (hD.const_mul Q)).div_const (Real.sqrt 2 * (P^2 + Q^2))
    change deriv (fun t => (fun q => muQuotient d (oddB f) q 0) (Function.update z 2 t)) (z 2) = _
    rw [hfun, hder.deriv, div_eq_iff hne]
    linear_combination P * e4 + Q * e3
  · change spatialCoordDeriv (fun q => muQuotient d (oddB f) q 1) z 2 =
      (weight d z)⁻¹ * co 4 5 f z
    have hfun : (fun t => (fun q => muQuotient d (oddB f) q 1) (Function.update z 2 t)) =
        fun t => (P * co 4 1 f (Function.update z 2 t) +
          Q * co 4 0 f (Function.update z 2 t)) / (Real.sqrt 2 * (P^2 + Q^2)) := by
      funext t
      change (polyP d (Function.update z 2 t) * co 4 1 f (Function.update z 2 t) +
          polyQ (Function.update z 2 t) * co 4 0 f (Function.update z 2 t)) /
          (Real.sqrt 2 * ((polyP d (Function.update z 2 t))^2 +
            (polyQ (Function.update z 2 t))^2)) = _
      rw [polyP_update, polyQ_update]
    have hder := ((hD.const_mul P).add (hB.const_mul Q)).div_const (Real.sqrt 2 * (P^2 + Q^2))
    change deriv (fun t => (fun q => muQuotient d (oddB f) q 1) (Function.update z 2 t)) (z 2) = _
    rw [hfun, hder.deriv, div_eq_iff hne]
    linear_combination (-P) * e3 + Q * e4

end KerRealOddSixMuVertical214
