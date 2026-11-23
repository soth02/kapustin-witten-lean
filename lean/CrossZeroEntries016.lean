/-
Packet 016 -- `CrossZeroEntries016`: every RAW `R096` matrix entry that occurs in
an ENTRY-LEVEL-ZERO ordered cross-block pairing, proved zero through the ACCEPTED
098 bridge `KWPhysicalBridge098.R096_eq_Rtab098_all` (unconditional in `h`).

These are the entries for which the frozen 097 sparse table has no arm at all;
they are zero as Laurent expressions, before any use of `s ^ 2 = 1 - h ^ 2`.
The pairings that DO need the curve are proved separately.
-/
import RawBlocks016

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWCrossZero016

open KWZeroRaw012 KWPhysK2096


noncomputable def w0 : Fin 24 := ⟨0, by norm_num⟩
noncomputable def w1 : Fin 24 := ⟨1, by norm_num⟩
noncomputable def w2 : Fin 24 := ⟨2, by norm_num⟩
noncomputable def w3 : Fin 24 := ⟨3, by norm_num⟩
noncomputable def w4 : Fin 24 := ⟨4, by norm_num⟩
noncomputable def w5 : Fin 24 := ⟨5, by norm_num⟩
noncomputable def w6 : Fin 24 := ⟨6, by norm_num⟩
noncomputable def w7 : Fin 24 := ⟨7, by norm_num⟩
noncomputable def w8 : Fin 24 := ⟨8, by norm_num⟩
noncomputable def w9 : Fin 24 := ⟨9, by norm_num⟩
noncomputable def w10 : Fin 24 := ⟨10, by norm_num⟩
noncomputable def w11 : Fin 24 := ⟨11, by norm_num⟩
noncomputable def w12 : Fin 24 := ⟨12, by norm_num⟩
noncomputable def w13 : Fin 24 := ⟨13, by norm_num⟩
noncomputable def w14 : Fin 24 := ⟨14, by norm_num⟩
noncomputable def w15 : Fin 24 := ⟨15, by norm_num⟩
noncomputable def w16 : Fin 24 := ⟨16, by norm_num⟩
noncomputable def w17 : Fin 24 := ⟨17, by norm_num⟩
noncomputable def w18 : Fin 24 := ⟨18, by norm_num⟩
noncomputable def w19 : Fin 24 := ⟨19, by norm_num⟩
noncomputable def w20 : Fin 24 := ⟨20, by norm_num⟩
noncomputable def w21 : Fin 24 := ⟨21, by norm_num⟩
noncomputable def w22 : Fin 24 := ⟨22, by norm_num⟩
noncomputable def w23 : Fin 24 := ⟨23, by norm_num⟩

theorem Rz_0_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w1 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_0_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w2 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_0_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w3 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_0_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_0_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w6 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_0_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_0_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w9 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_0_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w11 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_0_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w12 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_0_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w13 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_0_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_0_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_0_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_0_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_0_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_0_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_0_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w21 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_0_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w22 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_0_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w0 w23 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_1_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w0 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_1_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w2 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_1_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_1_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_1_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w6 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_1_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_1_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_1_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w10 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_1_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w11 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_1_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w12 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_1_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w13 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_1_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w14 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_1_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_1_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_1_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_1_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_1_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w21 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_1_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w1 w22 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_2_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w0 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_2_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w1 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_2_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w3 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_2_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_2_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_2_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_2_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_2_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w9 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_2_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w10 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_2_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w11 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_2_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w13 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_2_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w14 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_2_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_2_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_2_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_2_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_2_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w21 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_2_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w2 w23 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_3_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w0 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_3_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w2 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_3_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_3_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_3_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w6 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_3_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_3_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_3_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w10 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_3_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w11 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_3_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w12 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_3_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w13 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_3_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w14 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_3_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_3_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_3_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_3_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_3_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w21 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_3_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w3 w22 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_4_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w1 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_4_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w2 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_4_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w3 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_4_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_4_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w6 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_4_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_4_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w9 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_4_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w11 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_4_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w12 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_4_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w13 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_4_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_4_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_4_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_4_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_4_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_4_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w21 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_4_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w22 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_4_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w4 w23 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_5_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w0 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_5_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w1 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_5_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w2 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_5_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w3 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_5_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_5_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w6 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_5_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_5_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w9 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_5_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w10 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_5_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w12 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_5_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w14 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_5_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_5_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_5_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_5_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_5_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_5_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w22 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_5_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w5 w23 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_6_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w0 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_6_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w1 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_6_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w3 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_6_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_6_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_6_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_6_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_6_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w9 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_6_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w10 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_6_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w11 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_6_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w13 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_6_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w14 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_6_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_6_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_6_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_6_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_6_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w21 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_6_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w6 w23 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_7_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w0 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_7_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w1 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_7_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w2 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_7_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w3 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_7_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_7_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w6 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_7_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_7_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w9 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_7_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w10 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_7_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w12 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_7_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w14 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_7_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_7_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_7_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_7_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_7_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_7_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w22 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_7_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w7 w23 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_8_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w1 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_8_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w2 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_8_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w3 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_8_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_8_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w6 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_8_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_8_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w9 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_8_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w11 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_8_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w12 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_8_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w13 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_8_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_8_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_8_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_8_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_8_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_8_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w21 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_8_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w22 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_8_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w8 w23 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_9_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w0 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_9_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w2 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_9_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_9_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_9_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w6 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_9_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_9_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_9_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w10 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_9_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w11 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_9_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w12 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_9_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w13 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_9_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w14 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_9_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_9_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_9_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_9_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_9_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w21 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_9_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w9 w22 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_10_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w1 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_10_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w2 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_10_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w3 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_10_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_10_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w6 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_10_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_10_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w9 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_10_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w11 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_10_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w12 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_10_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w13 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_10_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_10_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_10_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_10_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_10_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_10_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w21 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_10_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w22 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_10_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w10 w23 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_11_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w0 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_11_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w1 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_11_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w2 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_11_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w3 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_11_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_11_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w6 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_11_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_11_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w9 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_11_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w10 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_11_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w12 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_11_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w14 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_11_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_11_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_11_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_11_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_11_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_11_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w22 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_11_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w11 w23 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_12_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w0 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_12_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w1 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_12_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w3 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_12_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_12_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_12_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_12_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_12_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w9 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_12_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w10 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_12_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w11 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_12_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w13 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_12_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w14 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_12_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_12_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_12_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_12_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_12_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w21 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_12_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w12 w23 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_13_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w0 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_13_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w1 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_13_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w2 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_13_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w3 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_13_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_13_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w6 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_13_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_13_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w9 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_13_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w10 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_13_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w12 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_13_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w14 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_13_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_13_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_13_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_13_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_13_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_13_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w22 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_13_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w13 w23 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_14_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w1 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_14_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w2 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_14_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w3 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_14_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_14_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w6 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_14_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_14_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w9 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_14_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w11 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_14_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w12 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_14_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w13 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_14_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_14_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_14_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_14_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_14_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_14_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w21 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_14_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w22 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_14_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w14 w23 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_15_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w0 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_15_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w1 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_15_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w2 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_15_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w3 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_15_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_15_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w6 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_15_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_15_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w9 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_15_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w10 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_15_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w12 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_15_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w14 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_15_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_15_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_15_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_15_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_15_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_15_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w22 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_15_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w15 w23 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_16_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w0 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_16_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w1 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_16_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w3 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_16_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_16_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_16_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_16_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_16_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w9 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_16_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w10 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_16_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w11 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_16_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w13 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_16_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w14 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_16_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_16_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_16_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_16_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_16_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w21 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_16_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w16 w23 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_17_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w0 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_17_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w2 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_17_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_17_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_17_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w6 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_17_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_17_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_17_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w10 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_17_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w11 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_17_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w12 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_17_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w13 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_17_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w14 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_17_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_17_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_17_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_17_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_17_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w21 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_17_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w17 w22 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_18_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w1 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_18_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w2 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_18_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w3 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_18_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_18_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w6 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_18_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_18_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w9 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_18_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w11 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_18_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w12 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_18_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w13 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_18_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_18_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_18_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_18_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_18_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_18_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w21 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_18_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w22 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_18_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w18 w23 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_19_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w0 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_19_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w2 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_19_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_19_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_19_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w6 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_19_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_19_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_19_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w10 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_19_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w11 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_19_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w12 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_19_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w13 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_19_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w14 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_19_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_19_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_19_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_19_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_19_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w21 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_19_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w19 w22 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_20_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w0 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_20_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w1 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_20_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w3 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_20_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_20_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_20_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_20_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_20_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w9 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_20_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w10 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_20_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w11 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_20_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w13 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_20_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w14 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_20_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_20_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_20_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_20_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_20_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w21 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_20_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w20 w23 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w0 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w1 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w2 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w3 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w6 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w9 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w10 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w12 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w14 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w22 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_21_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w21 w23 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_22_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w0 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_22_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w1 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_22_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w3 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_22_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_22_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_22_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_22_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_22_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w9 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_22_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w10 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_22_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w11 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_22_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w13 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_22_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w14 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_22_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_22_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w17 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_22_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_22_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w19 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_22_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w21 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_22_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w22 w23 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_23_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w0 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_23_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w2 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_23_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_23_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_23_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w6 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_23_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_23_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_23_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w10 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_23_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w11 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_23_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w12 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_23_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w13 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_23_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w14 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_23_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w15 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_23_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w16 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_23_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w18 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_23_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w20 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_23_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w21 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rz_23_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h w23 w22 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl

end KWCrossZero016
