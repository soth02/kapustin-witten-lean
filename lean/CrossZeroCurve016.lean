/-
Packet 016 -- `CrossZeroCurve016`: the curve-dependent ordered cross-block pairings
of clause X, the ones whose raw entries are NONZERO Laurent expressions and that
cancel only through the curve relation `sq096 h ^ 2 = 1 - h ^ 2`.
-/
import CrossZeroPairings016

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace KWCrossZero016

open KWZeroRaw012 KWPhysK2096 KWRawBlocks016


theorem Rv_0_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w4 = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_0_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w8 = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_0_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w10 = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_0_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w14 = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_1_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w1 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_1_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w3 = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_1_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w9 = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_1_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w17 = h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_1_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_1_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w23 = -(1 : ℝ) + sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_2_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w2 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_2_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w6 = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_2_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w12 = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_2_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w16 = -h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_2_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_2_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w22 = (1 : ℝ) - sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_3_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w1 = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_3_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w17 = -(2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_3_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w19 = (2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_3_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w23 = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_4_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w0 = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_4_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w4 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_4_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w8 = -(4 : ℝ) * h ^ 2 + (1 : ℝ) + sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_4_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w10 = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_4_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w14 = (2 : ℝ) * h ^ 3 / sq096 h - (2 : ℝ) * h * sq096 h - h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_4_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w18 = -(2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_5_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w5 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_5_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w7 = (4 : ℝ) * h ^ 2 - (1 : ℝ) - sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_5_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w11 = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_5_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w13 = -(2 : ℝ) * h ^ 3 / sq096 h + (2 : ℝ) * h * sq096 h + h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_5_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w15 = (2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_5_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w21 = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_6_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w2 = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_6_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w16 = (2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_6_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w20 = (2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_6_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w22 = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_7_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w5 = (4 : ℝ) * h ^ 2 - (1 : ℝ) - sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_7_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w7 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_7_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w11 = (2 : ℝ) * h ^ 3 / sq096 h - (2 : ℝ) * h * sq096 h - h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_7_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w13 = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_7_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w15 = -(2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_7_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w21 = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_8_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w0 = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_8_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w4 = -(4 : ℝ) * h ^ 2 + (1 : ℝ) + sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_8_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w8 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_8_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w10 = -(2 : ℝ) * h ^ 3 / sq096 h + (2 : ℝ) * h * sq096 h + h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_8_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w14 = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_8_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w18 = -(2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_9_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w1 = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_9_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w17 = -h ^ 2 / sq096 h + sq096 h + (1 : ℝ) / sq096 h + (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_9_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w19 = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h - (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_9_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w23 = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_10_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w0 = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_10_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_10_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w8 = -(2 : ℝ) * h ^ 3 / sq096 h + (2 : ℝ) * h * sq096 h + h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_10_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w10 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_10_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w14 = -(4 : ℝ) * h ^ 2 + (3 : ℝ) - sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_10_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w18 = -h ^ 2 / sq096 h + sq096 h + (1 : ℝ) / sq096 h + (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_11_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_11_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w7 = (2 : ℝ) * h ^ 3 / sq096 h - (2 : ℝ) * h * sq096 h - h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_11_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w11 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_11_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w13 = (4 : ℝ) * h ^ 2 - (3 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_11_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w15 = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h - (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_11_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w21 = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_12_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w2 = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_12_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w16 = -h ^ 2 / sq096 h + sq096 h + (1 : ℝ) / sq096 h + (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_12_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w20 = -h ^ 2 / sq096 h + sq096 h + (1 : ℝ) / sq096 h + (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_12_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w22 = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_13_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w5 = -(2 : ℝ) * h ^ 3 / sq096 h + (2 : ℝ) * h * sq096 h + h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_13_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_13_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w11 = (4 : ℝ) * h ^ 2 - (3 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_13_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w13 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_13_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w15 = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h - (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_13_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w21 = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_14_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w0 = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_14_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w4 = (2 : ℝ) * h ^ 3 / sq096 h - (2 : ℝ) * h * sq096 h - h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_14_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_14_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w10 = -(4 : ℝ) * h ^ 2 + (3 : ℝ) - sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_14_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w14 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_14_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w18 = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h - (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_15_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w5 = (2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_15_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w7 = -(2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_15_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w11 = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h - (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_15_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w13 = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h - (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_15_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w21 = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_16_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w2 = -h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_16_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w6 = (2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_16_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w12 = -h ^ 2 / sq096 h + sq096 h + (1 : ℝ) / sq096 h + (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_16_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w16 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_16_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w20 = -(1 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_16_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w22 = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_17_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w1 = h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_17_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w3 = -(2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_17_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w9 = -h ^ 2 / sq096 h + sq096 h + (1 : ℝ) / sq096 h + (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_17_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w17 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_17_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w19 = (1 : ℝ) - sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_17_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w23 = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_18_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w0 = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_18_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w4 = -(2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_18_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w8 = -(2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_18_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w10 = -h ^ 2 / sq096 h + sq096 h + (1 : ℝ) / sq096 h + (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_18_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w14 = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h - (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_19_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w1 = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_19_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w3 = (2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_19_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w9 = h ^ 2 / sq096 h - sq096 h - (1 : ℝ) / sq096 h - (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_19_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w17 = (1 : ℝ) - sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_19_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w19 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_19_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w23 = -h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_20_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w2 = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_20_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w6 = (2 : ℝ) * h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_20_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w12 = -h ^ 2 / sq096 h + sq096 h + (1 : ℝ) / sq096 h + (2 : ℝ) * sq096 h / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_20_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w16 = -(1 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_20_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w20 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_20_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w22 = h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_21_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w5 = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_21_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w7 = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_21_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w11 = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_21_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w13 = -(2 : ℝ) * h - (2 : ℝ) * sq096 h ^ 2 / h + (2 : ℝ) / h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_22_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w2 = (1 : ℝ) - sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_22_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w6 = h ^ 2 / sq096 h + sq096 h - (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_22_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w12 = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_22_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_22_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w20 = h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_22_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w22 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_23_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w1 = -(1 : ℝ) + sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_23_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w3 = -h ^ 2 / sq096 h - sq096 h + (1 : ℝ) / sq096 h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_23_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w9 = (2 : ℝ) * h + (2 : ℝ) * sq096 h ^ 2 / h - (2 : ℝ) / h := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_23_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_23_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w19 = -h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rv_23_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w23 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

theorem crossC_a0_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w18 w18 w18 w18 w10 w14 w10 w14 1 0 0 0 1 1 0 0,
    Rv_18_10 h h0 h1, Rv_18_14 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_a1_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w4 w8 w4 w8 w4 w8 w4 w8 1 1 0 0 1 (-1) 0 0,
    Rv_4_4 h h0 h1, Rv_4_8 h h0 h1, Rv_8_4 h h0 h1, Rv_8_8 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_a1_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w4 w8 w4 w8 w10 w14 w10 w14 1 1 0 0 1 1 0 0,
    Rv_4_10 h h0 h1, Rv_4_14 h h0 h1, Rv_8_10 h h0 h1, Rv_8_14 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_a1_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w4 w8 w4 w8 w0 w0 w0 w0 1 1 0 0 1 0 0 0,
    Rv_4_0 h h0 h1, Rv_8_0 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_a2_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w10 w14 w10 w14 w4 w8 w4 w8 (-1) 1 0 0 1 (-1) 0 0,
    Rv_10_4 h h0 h1, Rv_10_8 h h0 h1, Rv_14_4 h h0 h1, Rv_14_8 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_a2_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w10 w14 w10 w14 w10 w14 w10 w14 (-1) 1 0 0 1 1 0 0,
    Rv_10_10 h h0 h1, Rv_10_14 h h0 h1, Rv_14_10 h h0 h1, Rv_14_14 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_a2_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w10 w14 w10 w14 w0 w0 w0 w0 (-1) 1 0 0 1 0 0 0,
    Rv_10_0 h h0 h1, Rv_14_0 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_b1_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w5 w7 w5 w7 w5 w7 w5 w7 1 (-1) 0 0 1 1 0 0,
    Rv_5_5 h h0 h1, Rv_5_7 h h0 h1, Rv_7_5 h h0 h1, Rv_7_7 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_b1_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w5 w7 w5 w7 w11 w13 w11 w13 1 (-1) 0 0 1 (-1) 0 0,
    Rv_5_11 h h0 h1, Rv_5_13 h h0 h1, Rv_7_11 h h0 h1, Rv_7_13 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_b1_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w5 w7 w5 w7 w21 w21 w21 w21 1 (-1) 0 0 1 0 0 0,
    Rv_5_21 h h0 h1, Rv_7_21 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_b2_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w11 w13 w11 w13 w5 w7 w5 w7 (-1) (-1) 0 0 1 1 0 0,
    Rv_11_5 h h0 h1, Rv_11_7 h h0 h1, Rv_13_5 h h0 h1, Rv_13_7 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_b2_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w11 w13 w11 w13 w11 w13 w11 w13 (-1) (-1) 0 0 1 (-1) 0 0,
    Rv_11_11 h h0 h1, Rv_11_13 h h0 h1, Rv_13_11 h h0 h1, Rv_13_13 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_b2_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w11 w13 w11 w13 w21 w21 w21 w21 (-1) (-1) 0 0 1 0 0 0,
    Rv_11_21 h h0 h1, Rv_13_21 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_t0_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w3 w3 w3 w3 w1 w23 w1 w23 1 0 0 0 1 1 0 0,
    Rv_3_1 h h0 h1, Rv_3_23 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_t0_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w3 w3 w3 w3 w1 w23 w1 w23 1 0 0 0 1 (-1) 0 0,
    Rv_3_1 h h0 h1, Rv_3_23 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_t1_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w9 w9 w9 w9 w1 w23 w1 w23 1 0 0 0 1 1 0 0,
    Rv_9_1 h h0 h1, Rv_9_23 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_t1_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w9 w9 w9 w9 w17 w19 w17 w19 1 0 0 0 1 1 0 0,
    Rv_9_17 h h0 h1, Rv_9_19 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_t2_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w17 w19 w17 w19 w1 w23 w1 w23 1 (-1) 0 0 1 (-1) 0 0,
    Rv_17_1 h h0 h1, Rv_17_23 h h0 h1, Rv_19_1 h h0 h1, Rv_19_23 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_t2_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w17 w19 w17 w19 w17 w19 w17 w19 1 (-1) 0 0 1 1 0 0,
    Rv_17_17 h h0 h1, Rv_17_19 h h0 h1, Rv_19_17 h h0 h1, Rv_19_19 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_tp0_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w6 w6 w6 w6 w2 w22 w2 w22 1 0 0 0 1 (-1) 0 0,
    Rv_6_2 h h0 h1, Rv_6_22 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_tp1_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w12 w12 w12 w12 w2 w22 w2 w22 1 0 0 0 1 (-1) 0 0,
    Rv_12_2 h h0 h1, Rv_12_22 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_tp1_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w12 w12 w12 w12 w16 w20 w16 w20 1 0 0 0 1 (-1) 0 0,
    Rv_12_16 h h0 h1, Rv_12_20 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_tp2_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w16 w20 w16 w20 w2 w22 w2 w22 1 1 0 0 1 1 0 0,
    Rv_16_2 h h0 h1, Rv_16_22 h h0 h1, Rv_20_2 h h0 h1, Rv_20_22 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_tp2_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w16 w20 w16 w20 w16 w20 w16 w20 1 1 0 0 1 (-1) 0 0,
    Rv_16_16 h h0 h1, Rv_16_20 h h0 h1, Rv_20_16 h h0 h1, Rv_20_20 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_u1_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w4 w8 w4 w8 w4 w8 w4 w8 1 (-1) 0 0 1 1 0 0,
    Rv_4_4 h h0 h1, Rv_4_8 h h0 h1, Rv_8_4 h h0 h1, Rv_8_8 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_u1_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w4 w8 w4 w8 w10 w14 w10 w14 1 (-1) 0 0 (-1) 1 0 0,
    Rv_4_10 h h0 h1, Rv_4_14 h h0 h1, Rv_8_10 h h0 h1, Rv_8_14 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_v1_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w10 w14 w10 w14 w18 w18 w18 w18 1 1 0 0 1 0 0 0,
    Rv_10_18 h h0 h1, Rv_14_18 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_v1_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w10 w14 w10 w14 w4 w8 w4 w8 1 1 0 0 1 1 0 0,
    Rv_10_4 h h0 h1, Rv_10_8 h h0 h1, Rv_14_4 h h0 h1, Rv_14_8 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_v1_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w10 w14 w10 w14 w10 w14 w10 w14 1 1 0 0 (-1) 1 0 0,
    Rv_10_10 h h0 h1, Rv_10_14 h h0 h1, Rv_14_10 h h0 h1, Rv_14_14 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_u2_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w5 w7 w5 w7 w5 w7 w5 w7 1 1 0 0 1 (-1) 0 0,
    Rv_5_5 h h0 h1, Rv_5_7 h h0 h1, Rv_7_5 h h0 h1, Rv_7_7 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_u2_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w5 w7 w5 w7 w11 w13 w11 w13 1 1 0 0 (-1) (-1) 0 0,
    Rv_5_11 h h0 h1, Rv_5_13 h h0 h1, Rv_7_11 h h0 h1, Rv_7_13 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_v2_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w11 w13 w11 w13 w5 w7 w5 w7 1 (-1) 0 0 1 (-1) 0 0,
    Rv_11_5 h h0 h1, Rv_11_7 h h0 h1, Rv_13_5 h h0 h1, Rv_13_7 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_v2_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w11 w13 w11 w13 w11 w13 w11 w13 1 (-1) 0 0 (-1) (-1) 0 0,
    Rv_11_11 h h0 h1, Rv_11_13 h h0 h1, Rv_13_11 h h0 h1, Rv_13_13 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_v2_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w11 w13 w11 w13 w21 w21 w21 w21 1 (-1) 0 0 1 0 0 0,
    Rv_11_21 h h0 h1, Rv_13_21 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_s0_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w0 w0 w0 w0 w4 w8 w4 w8 1 0 0 0 1 1 0 0,
    Rv_0_4 h h0 h1, Rv_0_8 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_s0_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w0 w0 w0 w0 w10 w14 w10 w14 1 0 0 0 (-1) 1 0 0,
    Rv_0_10 h h0 h1, Rv_0_14 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_s21_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w21 w21 w21 w21 w5 w7 w5 w7 1 0 0 0 1 (-1) 0 0,
    Rv_21_5 h h0 h1, Rv_21_7 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_s21_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w21 w21 w21 w21 w11 w13 w11 w13 1 0 0 0 (-1) (-1) 0 0,
    Rv_21_11 h h0 h1, Rv_21_13 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_s21_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w21 w21 w21 w21 w11 w13 w11 w13 1 0 0 0 1 (-1) 0 0,
    Rv_21_11 h h0 h1, Rv_21_13 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_ap_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w1 w23 w1 w23 w3 w3 w3 w3 1 1 0 0 1 0 0 0,
    Rv_1_3 h h0 h1, Rv_23_3 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_ap_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w1 w23 w1 w23 w9 w9 w9 w9 1 1 0 0 1 0 0 0,
    Rv_1_9 h h0 h1, Rv_23_9 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_ap_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w1 w23 w1 w23 w1 w23 w1 w23 1 1 0 0 1 (-1) 0 0,
    Rv_1_1 h h0 h1, Rv_1_23 h h0 h1, Rv_23_1 h h0 h1, Rv_23_23 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_ap_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w1 w23 w1 w23 w17 w19 w17 w19 1 1 0 0 1 1 0 0,
    Rv_1_17 h h0 h1, Rv_1_19 h h0 h1, Rv_23_17 h h0 h1, Rv_23_19 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_am_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w1 w23 w1 w23 w3 w3 w3 w3 1 (-1) 0 0 1 0 0 0,
    Rv_1_3 h h0 h1, Rv_23_3 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_am_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w1 w23 w1 w23 w17 w19 w17 w19 1 (-1) 0 0 1 (-1) 0 0,
    Rv_1_17 h h0 h1, Rv_1_19 h h0 h1, Rv_23_17 h h0 h1, Rv_23_19 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_am_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w1 w23 w1 w23 w1 w23 w1 w23 1 (-1) 0 0 1 1 0 0,
    Rv_1_1 h h0 h1, Rv_1_23 h h0 h1, Rv_23_1 h h0 h1, Rv_23_23 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_bp_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w2 w22 w2 w22 w16 w20 w16 w20 1 1 0 0 1 1 0 0,
    Rv_2_16 h h0 h1, Rv_2_20 h h0 h1, Rv_22_16 h h0 h1, Rv_22_20 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_bp_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w2 w22 w2 w22 w2 w22 w2 w22 1 1 0 0 1 (-1) 0 0,
    Rv_2_2 h h0 h1, Rv_2_22 h h0 h1, Rv_22_2 h h0 h1, Rv_22_22 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_bm_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w2 w22 w2 w22 w6 w6 w6 w6 1 (-1) 0 0 1 0 0 0,
    Rv_2_6 h h0 h1, Rv_22_6 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_bm_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w2 w22 w2 w22 w12 w12 w12 w12 1 (-1) 0 0 1 0 0 0,
    Rv_2_12 h h0 h1, Rv_22_12 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_bm_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w2 w22 w2 w22 w2 w22 w2 w22 1 (-1) 0 0 1 1 0 0,
    Rv_2_2 h h0 h1, Rv_2_22 h h0 h1, Rv_22_2 h h0 h1, Rv_22_22 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_bm_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w2 w22 w2 w22 w16 w20 w16 w20 1 (-1) 0 0 1 (-1) 0 0,
    Rv_2_16 h h0 h1, Rv_2_20 h h0 h1, Rv_22_16 h h0 h1, Rv_22_20 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_ga_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w17 w19 w17 w19 w9 w9 w9 w9 1 1 0 0 1 0 0 0,
    Rv_17_9 h h0 h1, Rv_19_9 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_ga_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w17 w19 w17 w19 w17 w19 w17 w19 1 1 0 0 1 (-1) 0 0,
    Rv_17_17 h h0 h1, Rv_17_19 h h0 h1, Rv_19_17 h h0 h1, Rv_19_19 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_ga_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w17 w19 w17 w19 w1 w23 w1 w23 1 1 0 0 1 1 0 0,
    Rv_17_1 h h0 h1, Rv_17_23 h h0 h1, Rv_19_1 h h0 h1, Rv_19_23 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_de_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w16 w20 w16 w20 w12 w12 w12 w12 1 (-1) 0 0 1 0 0 0,
    Rv_16_12 h h0 h1, Rv_20_12 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_de_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w16 w20 w16 w20 w16 w20 w16 w20 1 (-1) 0 0 1 1 0 0,
    Rv_16_16 h h0 h1, Rv_16_20 h h0 h1, Rv_20_16 h h0 h1, Rv_20_20 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring
theorem crossC_de_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  rw [B012_quad_cross h w16 w20 w16 w20 w2 w22 w2 w22 1 (-1) 0 0 1 (-1) 0 0,
    Rv_16_2 h h0 h1, Rv_16_22 h h0 h1, Rv_20_2 h h0 h1, Rv_20_22 h h0 h1]
  field_simp
  first
    | linear_combination hs
    | linear_combination (2 : ℝ) * hs
    | linear_combination (-1 : ℝ) * hs
    | linear_combination (-2 : ℝ) * hs
    | linear_combination (4 : ℝ) * hs
    | linear_combination (-4 : ℝ) * hs
    | linear_combination (2 * h) * hs
    | linear_combination (-2 * h) * hs
    | linear_combination (2 * sq096 h) * hs
    | linear_combination (-2 * sq096 h) * hs
    | linear_combination (4 * h) * hs
    | linear_combination (-4 * h) * hs
    | linear_combination (h ^ 2) * hs
    | linear_combination (-(h ^ 2)) * hs
    | ring

end KWCrossZero016
