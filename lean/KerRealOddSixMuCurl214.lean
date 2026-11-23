import KerRealOddSixRawRows205
import KerRealEvenSixPolynomialAdapter1226
import KerRealEvenSixDefectSmoothness1227
import Mathlib.Analysis.Calculus.Deriv.Inv

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealOddSixMuCurl214
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWE3HExt146 KWTargetApproximation
open scoped ContDiff Topology

theorem line_deriv {g : SpatialPoint → ℝ} {z : SpatialPoint}
    (hg : DifferentiableAt ℝ g z) (j : Fin 3) :
    HasDerivAt (fun s => g (Function.update z j s)) (spatialCoordDeriv g z j) (z j) := by
  have h := hg.hasFDerivAt.comp_hasDerivAt_of_eq (z j)
    (hasDerivAt_update z j (z j)) (Function.update_eq_self j z).symm
  simpa only [← KerRealDefectCalculus1227.scd_eq_fderiv hg j] using h

theorem mu_curl214 (d : Data) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH)
    (hP : (polyP d z)^2 + (polyQ z)^2 ≠ 0)
    (hker : Hpt d (decode (proj 4 f)) z = 0) :
    pairDerivative (muQuotient d (oddB f)) 1 z 0 -
        pairDerivative (muQuotient d (oddB f)) 0 z 1 =
      (weight d z)⁻¹ * oddC f z 0 := by
  have hb (k : ℕ) (j : Fin 3) := line_deriv
    (((KerRealDefectCalculus1227.co_smooth hf 4 k).contDiffAt
      (KerRealDefectCalculus1227.spatialH_open.mem_nhds hz)).differentiableAt (by simp)) j
  have hpw : HasDerivAt (fun s => polyP d (Function.update z 1 s)) (-2*z 1) (z 1) := by
    convert ((hasDerivAt_const (z 1) ((z 0)^2)).sub ((hasDerivAt_id (z 1)).pow 2)).sub
      (hasDerivAt_const (z 1) (d.a^2)) using 1 <;> simp [polyP, Function.update] <;> ring
  have hpx : HasDerivAt (fun s => polyP d (Function.update z 0 s)) (2*z 0) (z 0) := by
    convert (((hasDerivAt_id (z 0)).pow 2).sub (hasDerivAt_const (z 0) ((z 1)^2))).sub
      (hasDerivAt_const (z 0) (d.a^2)) using 1 <;> simp [polyP, Function.update] <;> ring
  have hqw : HasDerivAt (fun s => polyQ (Function.update z 1 s)) (2*z 0) (z 1) := by
    convert (hasDerivAt_id (z 1)).const_mul (2*z 0) using 1 <;> simp [polyQ, Function.update]
  have hqx : HasDerivAt (fun s => polyQ (Function.update z 0 s)) (2*z 1) (z 0) := by
    convert ((hasDerivAt_id (z 0)).const_mul 2).mul_const (z 1) using 1 <;> simp [polyQ, Function.update] <;> ring
  have hr : Real.sqrt 2 ≠ 0 := by positivity
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd : Real.sqrt 2 * ((polyP d z)^2 + (polyQ z)^2) ≠ 0 := mul_ne_zero hr hP
  have hw := (((hpw.mul (hb 0 1)).sub (hqw.mul (hb 1 1))).div
    (((hpw.pow 2).add (hqw.pow 2)).const_mul (Real.sqrt 2)) hd).deriv
  have hx := (((hpx.mul (hb 1 0)).add (hqx.mul (hb 0 0))).div
    (((hpx.pow 2).add (hqx.pow 2)).const_mul (Real.sqrt 2)) hd).deriv
  simp only [Function.update_eq_self] at hw hx
  change spatialCoordDeriv (fun q => (polyP d q * co 4 0 f q - polyQ q * co 4 1 f q) /
      (Real.sqrt 2 * ((polyP d q)^2 + (polyQ q)^2))) z 1 -
    spatialCoordDeriv (fun q => (polyP d q * co 4 1 f q + polyQ q * co 4 0 f q) /
      (Real.sqrt 2 * ((polyP d q)^2 + (polyQ q)^2))) z 0 = _
  rw [show spatialCoordDeriv (fun q => (polyP d q * co 4 0 f q - polyQ q * co 4 1 f q) /
      (Real.sqrt 2 * ((polyP d q)^2 + (polyQ q)^2))) z 1 = _ from hw,
    show spatialCoordDeriv (fun q => (polyP d q * co 4 1 f q + polyQ q * co 4 0 f q) /
      (Real.sqrt 2 * ((polyP d q)^2 + (polyQ q)^2))) z 0 = _ from hx]
  have rows := (KerRealOddSixRawRows205.hpt_eq_zero_iff_residuals_odd6205 d f hf z hz).mp hker
  dsimp only at rows
  have e5 := rows.2.2.2.2.1
  have e6 := rows.2.2.2.2.2.1
  rw [(KerRealEvenSixPolynomialAdapter1226.polynomial_adapter1226 d z).1,
    (KerRealEvenSixPolynomialAdapter1226.polynomial_adapter1226 d z).2] at e5 e6
  change _ = (weight d z)⁻¹ * co 4 2 f z
  field_simp
  simp only [polyP, polyQ] at *
  linear_combination
    -(Real.sqrt 2 * ((z 0)^2 - (z 1)^2 - d.a^2) *
      (((z 0)^2 - (z 1)^2 - d.a^2)^2 + (2*z 0*z 1)^2)) * e5 -
    (Real.sqrt 2 * (2*z 0*z 1) *
      (((z 0)^2 - (z 1)^2 - d.a^2)^2 + (2*z 0*z 1)^2)) * e6

end KerRealOddSixMuCurl214
