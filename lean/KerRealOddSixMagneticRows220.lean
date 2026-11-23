import KerRealOddSixRawRows205
import KerRealEvenSixPolynomialAdapter1226
import KerRealSubharmonicReconstruction1153
import KerRealEvenSixDefectSmoothness1227

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealOddSixMagneticRows220
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWE3HExt146 KWTargetApproximation KerRealSubharmonicCalculus1153
open scoped ContDiff Topology

theorem odd6_magnetic_rows220 (d : Data) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (m : SpatialPoint → PairValue) (z : SpatialPoint) (hz : z ∈ spatialH)
    (hker : Hpt d (decode (proj 4 f)) z = 0)
    (hbm : oddB f z = Real.sqrt 2 • conjugateProduct d (m z) z) :
    (D 0 (co 4 3 f) z + D 1 (co 4 2 f) z + D 2 (co 4 4 f) z -
        (-g d 0 z) * co 4 3 f z - (-g d 1 z) * co 4 2 f z - (-g d 2 z) * co 4 4 f z =
      (2 * ((weight d z)⁻¹) ^ 2 * ((polyP d z) ^ 2 + (polyQ z) ^ 2)) * (weight d z * m z 0)) ∧
    (D 1 (co 4 3 f) z - D 0 (co 4 2 f) z - D 2 (fun p => -co 4 5 f p) z -
        (-g d 1 z) * co 4 3 f z + (-g d 0 z) * co 4 2 f z + (-g d 2 z) * (-co 4 5 f z) =
      (2 * ((weight d z)⁻¹) ^ 2 * ((polyP d z) ^ 2 + (polyQ z) ^ 2)) * (weight d z * m z 1)) := by
  have rows := (KerRealOddSixRawRows205.hpt_eq_zero_iff_residuals_odd6205 d f hf z hz).mp hker
  dsimp only at rows
  have e1 := rows.1
  have e2 := rows.2.1
  have hc := KerRealDefectCalculus1227.co_smooth hf
  have hp := KerRealEvenSixPolynomialAdapter1226.polynomial_adapter1226 d z
  change _ = _ at e1
  change _ = _ at e2
  rw [hp.1, hp.2] at e1 e2
  have hd0 := D_eq (co 4 2 f) (hc 4 2) z hz 0
  have hd1 := D_eq (co 4 2 f) (hc 4 2) z hz 1
  have hf0 := D_eq (co 4 3 f) (hc 4 3) z hz 0
  have hf1 := D_eq (co 4 3 f) (hc 4 3) z hz 1
  have hk2 := D_eq (co 4 4 f) (hc 4 4) z hz 2
  have hl2 := D_eq (co 4 5 f) (hc 4 5) z hz 2
  rw [← hd0, ← hf1, ← hl2] at e1
  rw [← hd1, ← hf0, ← hk2] at e2
  have b0 := congrArg (fun v : PairValue => v 0) hbm
  have b1 := congrArg (fun v : PairValue => v 1) hbm
  change co 4 0 f z = Real.sqrt 2 * (polyP d z * m z 0 + polyQ z * m z 1) at b0
  change co 4 1 f z = Real.sqrt 2 * (polyP d z * m z 1 - polyQ z * m z 0) at b1
  rw [b0, b1] at e1 e2
  have hr : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hw : (weight d z)⁻¹ * weight d z = 1 := inv_mul_cancel₀ (ne_of_gt (KerRealOddFourCurrent902.weight_pos d z))
  have s0 : Real.sqrt 2 * (weight d z)⁻¹ *
      (polyP d z * (Real.sqrt 2 * (polyP d z * m z 0 + polyQ z * m z 1)) -
       polyQ z * (Real.sqrt 2 * (polyP d z * m z 1 - polyQ z * m z 0))) =
      (2 * ((weight d z)⁻¹)^2 * ((polyP d z)^2 + (polyQ z)^2)) * (weight d z * m z 0) := by
    linear_combination (weight d z)⁻¹ * ((polyP d z)^2 + (polyQ z)^2) * m z 0 * hr -
      2 * (weight d z)⁻¹ * ((polyP d z)^2 + (polyQ z)^2) * m z 0 * hw
  have s1 : Real.sqrt 2 * (weight d z)⁻¹ *
      (polyP d z * (Real.sqrt 2 * (polyP d z * m z 1 - polyQ z * m z 0)) +
       polyQ z * (Real.sqrt 2 * (polyP d z * m z 0 + polyQ z * m z 1))) =
      (2 * ((weight d z)⁻¹)^2 * ((polyP d z)^2 + (polyQ z)^2)) * (weight d z * m z 1) := by
    linear_combination (weight d z)⁻¹ * ((polyP d z)^2 + (polyQ z)^2) * m z 1 * hr -
      2 * (weight d z)⁻¹ * ((polyP d z)^2 + (polyQ z)^2) * m z 1 * hw
  rw [s1] at e1
  rw [s0] at e2
  constructor
  · dsimp only [KerRealSubharmonicCalculus1153.g]
    linear_combination e2
  · rw [D_neg]
    dsimp only [KerRealSubharmonicCalculus1153.g]
    linear_combination -e1

end KerRealOddSixMagneticRows220
