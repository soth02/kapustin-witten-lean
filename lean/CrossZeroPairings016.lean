/-
Packet 016 -- `CrossZeroPairings016`: the ENTRY-LEVEL-ZERO part of clause X.

For every ORDERED pair of columns in two different blocks whose four raw matrix
entries are all absent from the frozen 097 table, the literal double sum
`B012 h (column) (column') = ∑_{i,j} c i * R096 h i j * d j` vanishes.
434 of the 524 ordered cross-block pairs are of this kind; the remaining 90 need
the curve relation and are NOT covered here.
-/
import CrossZeroEntries016

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWCrossZero016

open KWZeroRaw012 KWPhysK2096 KWRawBlocks016


theorem crossX_a0_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w15 w15 w15 w15 1 0 0 0 (-1) 0 0 0,
    Rz_18_15 h h0 h1]
  ring
theorem crossX_a0_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w5 w7 w5 w7 1 0 0 0 1 (-1) 0 0,
    Rz_18_5 h h0 h1, Rz_18_7 h h0 h1]
  ring
theorem crossX_a0_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w11 w13 w11 w13 1 0 0 0 (-1) (-1) 0 0,
    Rz_18_11 h h0 h1, Rz_18_13 h h0 h1]
  ring
theorem crossX_a0_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w3 w3 w3 w3 1 0 0 0 1 0 0 0,
    Rz_18_3 h h0 h1]
  ring
theorem crossX_a0_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w9 w9 w9 w9 1 0 0 0 1 0 0 0,
    Rz_18_9 h h0 h1]
  ring
theorem crossX_a0_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w17 w19 w17 w19 1 0 0 0 1 (-1) 0 0,
    Rz_18_17 h h0 h1, Rz_18_19 h h0 h1]
  ring
theorem crossX_a0_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w6 w6 w6 w6 1 0 0 0 1 0 0 0,
    Rz_18_6 h h0 h1]
  ring
theorem crossX_a0_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w12 w12 w12 w12 1 0 0 0 1 0 0 0,
    Rz_18_12 h h0 h1]
  ring
theorem crossX_a0_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w16 w20 w16 w20 1 0 0 0 1 1 0 0,
    Rz_18_16 h h0 h1, Rz_18_20 h h0 h1]
  ring
theorem crossX_a0_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w5 w7 w5 w7 1 0 0 0 1 1 0 0,
    Rz_18_5 h h0 h1, Rz_18_7 h h0 h1]
  ring
theorem crossX_a0_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w11 w13 w11 w13 1 0 0 0 1 (-1) 0 0,
    Rz_18_11 h h0 h1, Rz_18_13 h h0 h1]
  ring
theorem crossX_a0_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w21 w21 w21 w21 1 0 0 0 1 0 0 0,
    Rz_18_21 h h0 h1]
  ring
theorem crossX_a0_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w1 w23 w1 w23 1 0 0 0 1 1 0 0,
    Rz_18_1 h h0 h1, Rz_18_23 h h0 h1]
  ring
theorem crossX_a0_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w1 w23 w1 w23 1 0 0 0 1 (-1) 0 0,
    Rz_18_1 h h0 h1, Rz_18_23 h h0 h1]
  ring
theorem crossX_a0_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w2 w22 w2 w22 1 0 0 0 1 1 0 0,
    Rz_18_2 h h0 h1, Rz_18_22 h h0 h1]
  ring
theorem crossX_a0_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w2 w22 w2 w22 1 0 0 0 1 (-1) 0 0,
    Rz_18_2 h h0 h1, Rz_18_22 h h0 h1]
  ring
theorem crossX_a0_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w17 w19 w17 w19 1 0 0 0 1 1 0 0,
    Rz_18_17 h h0 h1, Rz_18_19 h h0 h1]
  ring
theorem crossX_a0_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w16 w20 w16 w20 1 0 0 0 1 (-1) 0 0,
    Rz_18_16 h h0 h1, Rz_18_20 h h0 h1]
  ring
theorem crossX_a1_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w15 w15 w15 w15 1 1 0 0 (-1) 0 0 0,
    Rz_4_15 h h0 h1, Rz_8_15 h h0 h1]
  ring
theorem crossX_a1_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w5 w7 w5 w7 1 1 0 0 1 (-1) 0 0,
    Rz_4_5 h h0 h1, Rz_4_7 h h0 h1, Rz_8_5 h h0 h1, Rz_8_7 h h0 h1]
  ring
theorem crossX_a1_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w11 w13 w11 w13 1 1 0 0 (-1) (-1) 0 0,
    Rz_4_11 h h0 h1, Rz_4_13 h h0 h1, Rz_8_11 h h0 h1, Rz_8_13 h h0 h1]
  ring
theorem crossX_a1_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w3 w3 w3 w3 1 1 0 0 1 0 0 0,
    Rz_4_3 h h0 h1, Rz_8_3 h h0 h1]
  ring
theorem crossX_a1_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w9 w9 w9 w9 1 1 0 0 1 0 0 0,
    Rz_4_9 h h0 h1, Rz_8_9 h h0 h1]
  ring
theorem crossX_a1_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w17 w19 w17 w19 1 1 0 0 1 (-1) 0 0,
    Rz_4_17 h h0 h1, Rz_4_19 h h0 h1, Rz_8_17 h h0 h1, Rz_8_19 h h0 h1]
  ring
theorem crossX_a1_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w6 w6 w6 w6 1 1 0 0 1 0 0 0,
    Rz_4_6 h h0 h1, Rz_8_6 h h0 h1]
  ring
theorem crossX_a1_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w12 w12 w12 w12 1 1 0 0 1 0 0 0,
    Rz_4_12 h h0 h1, Rz_8_12 h h0 h1]
  ring
theorem crossX_a1_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w16 w20 w16 w20 1 1 0 0 1 1 0 0,
    Rz_4_16 h h0 h1, Rz_4_20 h h0 h1, Rz_8_16 h h0 h1, Rz_8_20 h h0 h1]
  ring
theorem crossX_a1_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w5 w7 w5 w7 1 1 0 0 1 1 0 0,
    Rz_4_5 h h0 h1, Rz_4_7 h h0 h1, Rz_8_5 h h0 h1, Rz_8_7 h h0 h1]
  ring
theorem crossX_a1_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w11 w13 w11 w13 1 1 0 0 1 (-1) 0 0,
    Rz_4_11 h h0 h1, Rz_4_13 h h0 h1, Rz_8_11 h h0 h1, Rz_8_13 h h0 h1]
  ring
theorem crossX_a1_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w21 w21 w21 w21 1 1 0 0 1 0 0 0,
    Rz_4_21 h h0 h1, Rz_8_21 h h0 h1]
  ring
theorem crossX_a1_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w1 w23 w1 w23 1 1 0 0 1 1 0 0,
    Rz_4_1 h h0 h1, Rz_4_23 h h0 h1, Rz_8_1 h h0 h1, Rz_8_23 h h0 h1]
  ring
theorem crossX_a1_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w1 w23 w1 w23 1 1 0 0 1 (-1) 0 0,
    Rz_4_1 h h0 h1, Rz_4_23 h h0 h1, Rz_8_1 h h0 h1, Rz_8_23 h h0 h1]
  ring
theorem crossX_a1_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w2 w22 w2 w22 1 1 0 0 1 1 0 0,
    Rz_4_2 h h0 h1, Rz_4_22 h h0 h1, Rz_8_2 h h0 h1, Rz_8_22 h h0 h1]
  ring
theorem crossX_a1_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w2 w22 w2 w22 1 1 0 0 1 (-1) 0 0,
    Rz_4_2 h h0 h1, Rz_4_22 h h0 h1, Rz_8_2 h h0 h1, Rz_8_22 h h0 h1]
  ring
theorem crossX_a1_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w17 w19 w17 w19 1 1 0 0 1 1 0 0,
    Rz_4_17 h h0 h1, Rz_4_19 h h0 h1, Rz_8_17 h h0 h1, Rz_8_19 h h0 h1]
  ring
theorem crossX_a1_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 1 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w16 w20 w16 w20 1 1 0 0 1 (-1) 0 0,
    Rz_4_16 h h0 h1, Rz_4_20 h h0 h1, Rz_8_16 h h0 h1, Rz_8_20 h h0 h1]
  ring
theorem crossX_a2_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w15 w15 w15 w15 (-1) 1 0 0 (-1) 0 0 0,
    Rz_10_15 h h0 h1, Rz_14_15 h h0 h1]
  ring
theorem crossX_a2_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w5 w7 w5 w7 (-1) 1 0 0 1 (-1) 0 0,
    Rz_10_5 h h0 h1, Rz_10_7 h h0 h1, Rz_14_5 h h0 h1, Rz_14_7 h h0 h1]
  ring
theorem crossX_a2_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w11 w13 w11 w13 (-1) 1 0 0 (-1) (-1) 0 0,
    Rz_10_11 h h0 h1, Rz_10_13 h h0 h1, Rz_14_11 h h0 h1, Rz_14_13 h h0 h1]
  ring
theorem crossX_a2_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w3 w3 w3 w3 (-1) 1 0 0 1 0 0 0,
    Rz_10_3 h h0 h1, Rz_14_3 h h0 h1]
  ring
theorem crossX_a2_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w9 w9 w9 w9 (-1) 1 0 0 1 0 0 0,
    Rz_10_9 h h0 h1, Rz_14_9 h h0 h1]
  ring
theorem crossX_a2_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w17 w19 w17 w19 (-1) 1 0 0 1 (-1) 0 0,
    Rz_10_17 h h0 h1, Rz_10_19 h h0 h1, Rz_14_17 h h0 h1, Rz_14_19 h h0 h1]
  ring
theorem crossX_a2_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w6 w6 w6 w6 (-1) 1 0 0 1 0 0 0,
    Rz_10_6 h h0 h1, Rz_14_6 h h0 h1]
  ring
theorem crossX_a2_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w12 w12 w12 w12 (-1) 1 0 0 1 0 0 0,
    Rz_10_12 h h0 h1, Rz_14_12 h h0 h1]
  ring
theorem crossX_a2_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w16 w20 w16 w20 (-1) 1 0 0 1 1 0 0,
    Rz_10_16 h h0 h1, Rz_10_20 h h0 h1, Rz_14_16 h h0 h1, Rz_14_20 h h0 h1]
  ring
theorem crossX_a2_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w5 w7 w5 w7 (-1) 1 0 0 1 1 0 0,
    Rz_10_5 h h0 h1, Rz_10_7 h h0 h1, Rz_14_5 h h0 h1, Rz_14_7 h h0 h1]
  ring
theorem crossX_a2_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w11 w13 w11 w13 (-1) 1 0 0 1 (-1) 0 0,
    Rz_10_11 h h0 h1, Rz_10_13 h h0 h1, Rz_14_11 h h0 h1, Rz_14_13 h h0 h1]
  ring
theorem crossX_a2_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w21 w21 w21 w21 (-1) 1 0 0 1 0 0 0,
    Rz_10_21 h h0 h1, Rz_14_21 h h0 h1]
  ring
theorem crossX_a2_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w1 w23 w1 w23 (-1) 1 0 0 1 1 0 0,
    Rz_10_1 h h0 h1, Rz_10_23 h h0 h1, Rz_14_1 h h0 h1, Rz_14_23 h h0 h1]
  ring
theorem crossX_a2_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w1 w23 w1 w23 (-1) 1 0 0 1 (-1) 0 0,
    Rz_10_1 h h0 h1, Rz_10_23 h h0 h1, Rz_14_1 h h0 h1, Rz_14_23 h h0 h1]
  ring
theorem crossX_a2_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w2 w22 w2 w22 (-1) 1 0 0 1 1 0 0,
    Rz_10_2 h h0 h1, Rz_10_22 h h0 h1, Rz_14_2 h h0 h1, Rz_14_22 h h0 h1]
  ring
theorem crossX_a2_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w2 w22 w2 w22 (-1) 1 0 0 1 (-1) 0 0,
    Rz_10_2 h h0 h1, Rz_10_22 h h0 h1, Rz_14_2 h h0 h1, Rz_14_22 h h0 h1]
  ring
theorem crossX_a2_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w17 w19 w17 w19 (-1) 1 0 0 1 1 0 0,
    Rz_10_17 h h0 h1, Rz_10_19 h h0 h1, Rz_14_17 h h0 h1, Rz_14_19 h h0 h1]
  ring
theorem crossX_a2_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 (-1) 1 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w16 w20 w16 w20 (-1) 1 0 0 1 (-1) 0 0,
    Rz_10_16 h h0 h1, Rz_10_20 h h0 h1, Rz_14_16 h h0 h1, Rz_14_20 h h0 h1]
  ring
theorem crossX_b0_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w18 w18 w18 w18 (-1) 0 0 0 1 0 0 0,
    Rz_15_18 h h0 h1]
  ring
theorem crossX_b0_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w4 w8 w4 w8 (-1) 0 0 0 1 1 0 0,
    Rz_15_4 h h0 h1, Rz_15_8 h h0 h1]
  ring
theorem crossX_b0_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w10 w14 w10 w14 (-1) 0 0 0 (-1) 1 0 0,
    Rz_15_10 h h0 h1, Rz_15_14 h h0 h1]
  ring
theorem crossX_b0_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w3 w3 w3 w3 (-1) 0 0 0 1 0 0 0,
    Rz_15_3 h h0 h1]
  ring
theorem crossX_b0_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w9 w9 w9 w9 (-1) 0 0 0 1 0 0 0,
    Rz_15_9 h h0 h1]
  ring
theorem crossX_b0_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w17 w19 w17 w19 (-1) 0 0 0 1 (-1) 0 0,
    Rz_15_17 h h0 h1, Rz_15_19 h h0 h1]
  ring
theorem crossX_b0_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w6 w6 w6 w6 (-1) 0 0 0 1 0 0 0,
    Rz_15_6 h h0 h1]
  ring
theorem crossX_b0_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w12 w12 w12 w12 (-1) 0 0 0 1 0 0 0,
    Rz_15_12 h h0 h1]
  ring
theorem crossX_b0_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w16 w20 w16 w20 (-1) 0 0 0 1 1 0 0,
    Rz_15_16 h h0 h1, Rz_15_20 h h0 h1]
  ring
theorem crossX_b0_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w4 w8 w4 w8 (-1) 0 0 0 1 (-1) 0 0,
    Rz_15_4 h h0 h1, Rz_15_8 h h0 h1]
  ring
theorem crossX_b0_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w10 w14 w10 w14 (-1) 0 0 0 1 1 0 0,
    Rz_15_10 h h0 h1, Rz_15_14 h h0 h1]
  ring
theorem crossX_b0_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w0 w0 w0 w0 (-1) 0 0 0 1 0 0 0,
    Rz_15_0 h h0 h1]
  ring
theorem crossX_b0_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w1 w23 w1 w23 (-1) 0 0 0 1 1 0 0,
    Rz_15_1 h h0 h1, Rz_15_23 h h0 h1]
  ring
theorem crossX_b0_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w1 w23 w1 w23 (-1) 0 0 0 1 (-1) 0 0,
    Rz_15_1 h h0 h1, Rz_15_23 h h0 h1]
  ring
theorem crossX_b0_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w2 w22 w2 w22 (-1) 0 0 0 1 1 0 0,
    Rz_15_2 h h0 h1, Rz_15_22 h h0 h1]
  ring
theorem crossX_b0_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w2 w22 w2 w22 (-1) 0 0 0 1 (-1) 0 0,
    Rz_15_2 h h0 h1, Rz_15_22 h h0 h1]
  ring
theorem crossX_b0_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w17 w19 w17 w19 (-1) 0 0 0 1 1 0 0,
    Rz_15_17 h h0 h1, Rz_15_19 h h0 h1]
  ring
theorem crossX_b0_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w16 w20 w16 w20 (-1) 0 0 0 1 (-1) 0 0,
    Rz_15_16 h h0 h1, Rz_15_20 h h0 h1]
  ring
theorem crossX_b1_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w18 w18 w18 w18 1 (-1) 0 0 1 0 0 0,
    Rz_5_18 h h0 h1, Rz_7_18 h h0 h1]
  ring
theorem crossX_b1_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w4 w8 w4 w8 1 (-1) 0 0 1 1 0 0,
    Rz_5_4 h h0 h1, Rz_5_8 h h0 h1, Rz_7_4 h h0 h1, Rz_7_8 h h0 h1]
  ring
theorem crossX_b1_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w10 w14 w10 w14 1 (-1) 0 0 (-1) 1 0 0,
    Rz_5_10 h h0 h1, Rz_5_14 h h0 h1, Rz_7_10 h h0 h1, Rz_7_14 h h0 h1]
  ring
theorem crossX_b1_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w3 w3 w3 w3 1 (-1) 0 0 1 0 0 0,
    Rz_5_3 h h0 h1, Rz_7_3 h h0 h1]
  ring
theorem crossX_b1_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w9 w9 w9 w9 1 (-1) 0 0 1 0 0 0,
    Rz_5_9 h h0 h1, Rz_7_9 h h0 h1]
  ring
theorem crossX_b1_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w17 w19 w17 w19 1 (-1) 0 0 1 (-1) 0 0,
    Rz_5_17 h h0 h1, Rz_5_19 h h0 h1, Rz_7_17 h h0 h1, Rz_7_19 h h0 h1]
  ring
theorem crossX_b1_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w6 w6 w6 w6 1 (-1) 0 0 1 0 0 0,
    Rz_5_6 h h0 h1, Rz_7_6 h h0 h1]
  ring
theorem crossX_b1_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w12 w12 w12 w12 1 (-1) 0 0 1 0 0 0,
    Rz_5_12 h h0 h1, Rz_7_12 h h0 h1]
  ring
theorem crossX_b1_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w16 w20 w16 w20 1 (-1) 0 0 1 1 0 0,
    Rz_5_16 h h0 h1, Rz_5_20 h h0 h1, Rz_7_16 h h0 h1, Rz_7_20 h h0 h1]
  ring
theorem crossX_b1_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w4 w8 w4 w8 1 (-1) 0 0 1 (-1) 0 0,
    Rz_5_4 h h0 h1, Rz_5_8 h h0 h1, Rz_7_4 h h0 h1, Rz_7_8 h h0 h1]
  ring
theorem crossX_b1_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w10 w14 w10 w14 1 (-1) 0 0 1 1 0 0,
    Rz_5_10 h h0 h1, Rz_5_14 h h0 h1, Rz_7_10 h h0 h1, Rz_7_14 h h0 h1]
  ring
theorem crossX_b1_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w0 w0 w0 w0 1 (-1) 0 0 1 0 0 0,
    Rz_5_0 h h0 h1, Rz_7_0 h h0 h1]
  ring
theorem crossX_b1_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w1 w23 w1 w23 1 (-1) 0 0 1 1 0 0,
    Rz_5_1 h h0 h1, Rz_5_23 h h0 h1, Rz_7_1 h h0 h1, Rz_7_23 h h0 h1]
  ring
theorem crossX_b1_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w1 w23 w1 w23 1 (-1) 0 0 1 (-1) 0 0,
    Rz_5_1 h h0 h1, Rz_5_23 h h0 h1, Rz_7_1 h h0 h1, Rz_7_23 h h0 h1]
  ring
theorem crossX_b1_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w2 w22 w2 w22 1 (-1) 0 0 1 1 0 0,
    Rz_5_2 h h0 h1, Rz_5_22 h h0 h1, Rz_7_2 h h0 h1, Rz_7_22 h h0 h1]
  ring
theorem crossX_b1_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w2 w22 w2 w22 1 (-1) 0 0 1 (-1) 0 0,
    Rz_5_2 h h0 h1, Rz_5_22 h h0 h1, Rz_7_2 h h0 h1, Rz_7_22 h h0 h1]
  ring
theorem crossX_b1_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w17 w19 w17 w19 1 (-1) 0 0 1 1 0 0,
    Rz_5_17 h h0 h1, Rz_5_19 h h0 h1, Rz_7_17 h h0 h1, Rz_7_19 h h0 h1]
  ring
theorem crossX_b1_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 (-1) 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w16 w20 w16 w20 1 (-1) 0 0 1 (-1) 0 0,
    Rz_5_16 h h0 h1, Rz_5_20 h h0 h1, Rz_7_16 h h0 h1, Rz_7_20 h h0 h1]
  ring
theorem crossX_b2_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w18 w18 w18 w18 (-1) (-1) 0 0 1 0 0 0,
    Rz_11_18 h h0 h1, Rz_13_18 h h0 h1]
  ring
theorem crossX_b2_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w4 w8 w4 w8 (-1) (-1) 0 0 1 1 0 0,
    Rz_11_4 h h0 h1, Rz_11_8 h h0 h1, Rz_13_4 h h0 h1, Rz_13_8 h h0 h1]
  ring
theorem crossX_b2_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w10 w14 w10 w14 (-1) (-1) 0 0 (-1) 1 0 0,
    Rz_11_10 h h0 h1, Rz_11_14 h h0 h1, Rz_13_10 h h0 h1, Rz_13_14 h h0 h1]
  ring
theorem crossX_b2_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w3 w3 w3 w3 (-1) (-1) 0 0 1 0 0 0,
    Rz_11_3 h h0 h1, Rz_13_3 h h0 h1]
  ring
theorem crossX_b2_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w9 w9 w9 w9 (-1) (-1) 0 0 1 0 0 0,
    Rz_11_9 h h0 h1, Rz_13_9 h h0 h1]
  ring
theorem crossX_b2_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w17 w19 w17 w19 (-1) (-1) 0 0 1 (-1) 0 0,
    Rz_11_17 h h0 h1, Rz_11_19 h h0 h1, Rz_13_17 h h0 h1, Rz_13_19 h h0 h1]
  ring
theorem crossX_b2_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w6 w6 w6 w6 (-1) (-1) 0 0 1 0 0 0,
    Rz_11_6 h h0 h1, Rz_13_6 h h0 h1]
  ring
theorem crossX_b2_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w12 w12 w12 w12 (-1) (-1) 0 0 1 0 0 0,
    Rz_11_12 h h0 h1, Rz_13_12 h h0 h1]
  ring
theorem crossX_b2_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w16 w20 w16 w20 (-1) (-1) 0 0 1 1 0 0,
    Rz_11_16 h h0 h1, Rz_11_20 h h0 h1, Rz_13_16 h h0 h1, Rz_13_20 h h0 h1]
  ring
theorem crossX_b2_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w4 w8 w4 w8 (-1) (-1) 0 0 1 (-1) 0 0,
    Rz_11_4 h h0 h1, Rz_11_8 h h0 h1, Rz_13_4 h h0 h1, Rz_13_8 h h0 h1]
  ring
theorem crossX_b2_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w10 w14 w10 w14 (-1) (-1) 0 0 1 1 0 0,
    Rz_11_10 h h0 h1, Rz_11_14 h h0 h1, Rz_13_10 h h0 h1, Rz_13_14 h h0 h1]
  ring
theorem crossX_b2_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w0 w0 w0 w0 (-1) (-1) 0 0 1 0 0 0,
    Rz_11_0 h h0 h1, Rz_13_0 h h0 h1]
  ring
theorem crossX_b2_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w1 w23 w1 w23 (-1) (-1) 0 0 1 1 0 0,
    Rz_11_1 h h0 h1, Rz_11_23 h h0 h1, Rz_13_1 h h0 h1, Rz_13_23 h h0 h1]
  ring
theorem crossX_b2_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w1 w23 w1 w23 (-1) (-1) 0 0 1 (-1) 0 0,
    Rz_11_1 h h0 h1, Rz_11_23 h h0 h1, Rz_13_1 h h0 h1, Rz_13_23 h h0 h1]
  ring
theorem crossX_b2_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w2 w22 w2 w22 (-1) (-1) 0 0 1 1 0 0,
    Rz_11_2 h h0 h1, Rz_11_22 h h0 h1, Rz_13_2 h h0 h1, Rz_13_22 h h0 h1]
  ring
theorem crossX_b2_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w2 w22 w2 w22 (-1) (-1) 0 0 1 (-1) 0 0,
    Rz_11_2 h h0 h1, Rz_11_22 h h0 h1, Rz_13_2 h h0 h1, Rz_13_22 h h0 h1]
  ring
theorem crossX_b2_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w17 w19 w17 w19 (-1) (-1) 0 0 1 1 0 0,
    Rz_11_17 h h0 h1, Rz_11_19 h h0 h1, Rz_13_17 h h0 h1, Rz_13_19 h h0 h1]
  ring
theorem crossX_b2_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 (-1) (-1) 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w16 w20 w16 w20 (-1) (-1) 0 0 1 (-1) 0 0,
    Rz_11_16 h h0 h1, Rz_11_20 h h0 h1, Rz_13_16 h h0 h1, Rz_13_20 h h0 h1]
  ring
theorem crossX_t0_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w18 w18 w18 w18 1 0 0 0 1 0 0 0,
    Rz_3_18 h h0 h1]
  ring
theorem crossX_t0_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w4 w8 w4 w8 1 0 0 0 1 1 0 0,
    Rz_3_4 h h0 h1, Rz_3_8 h h0 h1]
  ring
theorem crossX_t0_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w10 w14 w10 w14 1 0 0 0 (-1) 1 0 0,
    Rz_3_10 h h0 h1, Rz_3_14 h h0 h1]
  ring
theorem crossX_t0_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w15 w15 w15 w15 1 0 0 0 (-1) 0 0 0,
    Rz_3_15 h h0 h1]
  ring
theorem crossX_t0_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w5 w7 w5 w7 1 0 0 0 1 (-1) 0 0,
    Rz_3_5 h h0 h1, Rz_3_7 h h0 h1]
  ring
theorem crossX_t0_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w11 w13 w11 w13 1 0 0 0 (-1) (-1) 0 0,
    Rz_3_11 h h0 h1, Rz_3_13 h h0 h1]
  ring
theorem crossX_t0_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w6 w6 w6 w6 1 0 0 0 1 0 0 0,
    Rz_3_6 h h0 h1]
  ring
theorem crossX_t0_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w12 w12 w12 w12 1 0 0 0 1 0 0 0,
    Rz_3_12 h h0 h1]
  ring
theorem crossX_t0_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w16 w20 w16 w20 1 0 0 0 1 1 0 0,
    Rz_3_16 h h0 h1, Rz_3_20 h h0 h1]
  ring
theorem crossX_t0_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w4 w8 w4 w8 1 0 0 0 1 (-1) 0 0,
    Rz_3_4 h h0 h1, Rz_3_8 h h0 h1]
  ring
theorem crossX_t0_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w10 w14 w10 w14 1 0 0 0 1 1 0 0,
    Rz_3_10 h h0 h1, Rz_3_14 h h0 h1]
  ring
theorem crossX_t0_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w5 w7 w5 w7 1 0 0 0 1 1 0 0,
    Rz_3_5 h h0 h1, Rz_3_7 h h0 h1]
  ring
theorem crossX_t0_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w11 w13 w11 w13 1 0 0 0 1 (-1) 0 0,
    Rz_3_11 h h0 h1, Rz_3_13 h h0 h1]
  ring
theorem crossX_t0_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w0 w0 w0 w0 1 0 0 0 1 0 0 0,
    Rz_3_0 h h0 h1]
  ring
theorem crossX_t0_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w21 w21 w21 w21 1 0 0 0 1 0 0 0,
    Rz_3_21 h h0 h1]
  ring
theorem crossX_t0_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w2 w22 w2 w22 1 0 0 0 1 1 0 0,
    Rz_3_2 h h0 h1, Rz_3_22 h h0 h1]
  ring
theorem crossX_t0_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w2 w22 w2 w22 1 0 0 0 1 (-1) 0 0,
    Rz_3_2 h h0 h1, Rz_3_22 h h0 h1]
  ring
theorem crossX_t0_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w16 w20 w16 w20 1 0 0 0 1 (-1) 0 0,
    Rz_3_16 h h0 h1, Rz_3_20 h h0 h1]
  ring
theorem crossX_t1_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w18 w18 w18 w18 1 0 0 0 1 0 0 0,
    Rz_9_18 h h0 h1]
  ring
theorem crossX_t1_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w4 w8 w4 w8 1 0 0 0 1 1 0 0,
    Rz_9_4 h h0 h1, Rz_9_8 h h0 h1]
  ring
theorem crossX_t1_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w10 w14 w10 w14 1 0 0 0 (-1) 1 0 0,
    Rz_9_10 h h0 h1, Rz_9_14 h h0 h1]
  ring
theorem crossX_t1_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w15 w15 w15 w15 1 0 0 0 (-1) 0 0 0,
    Rz_9_15 h h0 h1]
  ring
theorem crossX_t1_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w5 w7 w5 w7 1 0 0 0 1 (-1) 0 0,
    Rz_9_5 h h0 h1, Rz_9_7 h h0 h1]
  ring
theorem crossX_t1_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w11 w13 w11 w13 1 0 0 0 (-1) (-1) 0 0,
    Rz_9_11 h h0 h1, Rz_9_13 h h0 h1]
  ring
theorem crossX_t1_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w6 w6 w6 w6 1 0 0 0 1 0 0 0,
    Rz_9_6 h h0 h1]
  ring
theorem crossX_t1_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w12 w12 w12 w12 1 0 0 0 1 0 0 0,
    Rz_9_12 h h0 h1]
  ring
theorem crossX_t1_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w16 w20 w16 w20 1 0 0 0 1 1 0 0,
    Rz_9_16 h h0 h1, Rz_9_20 h h0 h1]
  ring
theorem crossX_t1_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w4 w8 w4 w8 1 0 0 0 1 (-1) 0 0,
    Rz_9_4 h h0 h1, Rz_9_8 h h0 h1]
  ring
theorem crossX_t1_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w10 w14 w10 w14 1 0 0 0 1 1 0 0,
    Rz_9_10 h h0 h1, Rz_9_14 h h0 h1]
  ring
theorem crossX_t1_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w5 w7 w5 w7 1 0 0 0 1 1 0 0,
    Rz_9_5 h h0 h1, Rz_9_7 h h0 h1]
  ring
theorem crossX_t1_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w11 w13 w11 w13 1 0 0 0 1 (-1) 0 0,
    Rz_9_11 h h0 h1, Rz_9_13 h h0 h1]
  ring
theorem crossX_t1_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w0 w0 w0 w0 1 0 0 0 1 0 0 0,
    Rz_9_0 h h0 h1]
  ring
theorem crossX_t1_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w21 w21 w21 w21 1 0 0 0 1 0 0 0,
    Rz_9_21 h h0 h1]
  ring
theorem crossX_t1_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w2 w22 w2 w22 1 0 0 0 1 1 0 0,
    Rz_9_2 h h0 h1, Rz_9_22 h h0 h1]
  ring
theorem crossX_t1_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w2 w22 w2 w22 1 0 0 0 1 (-1) 0 0,
    Rz_9_2 h h0 h1, Rz_9_22 h h0 h1]
  ring
theorem crossX_t1_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w16 w20 w16 w20 1 0 0 0 1 (-1) 0 0,
    Rz_9_16 h h0 h1, Rz_9_20 h h0 h1]
  ring
theorem crossX_t2_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w18 w18 w18 w18 1 (-1) 0 0 1 0 0 0,
    Rz_17_18 h h0 h1, Rz_19_18 h h0 h1]
  ring
theorem crossX_t2_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w4 w8 w4 w8 1 (-1) 0 0 1 1 0 0,
    Rz_17_4 h h0 h1, Rz_17_8 h h0 h1, Rz_19_4 h h0 h1, Rz_19_8 h h0 h1]
  ring
theorem crossX_t2_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w10 w14 w10 w14 1 (-1) 0 0 (-1) 1 0 0,
    Rz_17_10 h h0 h1, Rz_17_14 h h0 h1, Rz_19_10 h h0 h1, Rz_19_14 h h0 h1]
  ring
theorem crossX_t2_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w15 w15 w15 w15 1 (-1) 0 0 (-1) 0 0 0,
    Rz_17_15 h h0 h1, Rz_19_15 h h0 h1]
  ring
theorem crossX_t2_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w5 w7 w5 w7 1 (-1) 0 0 1 (-1) 0 0,
    Rz_17_5 h h0 h1, Rz_17_7 h h0 h1, Rz_19_5 h h0 h1, Rz_19_7 h h0 h1]
  ring
theorem crossX_t2_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w11 w13 w11 w13 1 (-1) 0 0 (-1) (-1) 0 0,
    Rz_17_11 h h0 h1, Rz_17_13 h h0 h1, Rz_19_11 h h0 h1, Rz_19_13 h h0 h1]
  ring
theorem crossX_t2_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w6 w6 w6 w6 1 (-1) 0 0 1 0 0 0,
    Rz_17_6 h h0 h1, Rz_19_6 h h0 h1]
  ring
theorem crossX_t2_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w12 w12 w12 w12 1 (-1) 0 0 1 0 0 0,
    Rz_17_12 h h0 h1, Rz_19_12 h h0 h1]
  ring
theorem crossX_t2_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w16 w20 w16 w20 1 (-1) 0 0 1 1 0 0,
    Rz_17_16 h h0 h1, Rz_17_20 h h0 h1, Rz_19_16 h h0 h1, Rz_19_20 h h0 h1]
  ring
theorem crossX_t2_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w4 w8 w4 w8 1 (-1) 0 0 1 (-1) 0 0,
    Rz_17_4 h h0 h1, Rz_17_8 h h0 h1, Rz_19_4 h h0 h1, Rz_19_8 h h0 h1]
  ring
theorem crossX_t2_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w10 w14 w10 w14 1 (-1) 0 0 1 1 0 0,
    Rz_17_10 h h0 h1, Rz_17_14 h h0 h1, Rz_19_10 h h0 h1, Rz_19_14 h h0 h1]
  ring
theorem crossX_t2_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w5 w7 w5 w7 1 (-1) 0 0 1 1 0 0,
    Rz_17_5 h h0 h1, Rz_17_7 h h0 h1, Rz_19_5 h h0 h1, Rz_19_7 h h0 h1]
  ring
theorem crossX_t2_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w11 w13 w11 w13 1 (-1) 0 0 1 (-1) 0 0,
    Rz_17_11 h h0 h1, Rz_17_13 h h0 h1, Rz_19_11 h h0 h1, Rz_19_13 h h0 h1]
  ring
theorem crossX_t2_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w0 w0 w0 w0 1 (-1) 0 0 1 0 0 0,
    Rz_17_0 h h0 h1, Rz_19_0 h h0 h1]
  ring
theorem crossX_t2_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w21 w21 w21 w21 1 (-1) 0 0 1 0 0 0,
    Rz_17_21 h h0 h1, Rz_19_21 h h0 h1]
  ring
theorem crossX_t2_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w2 w22 w2 w22 1 (-1) 0 0 1 1 0 0,
    Rz_17_2 h h0 h1, Rz_17_22 h h0 h1, Rz_19_2 h h0 h1, Rz_19_22 h h0 h1]
  ring
theorem crossX_t2_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w2 w22 w2 w22 1 (-1) 0 0 1 (-1) 0 0,
    Rz_17_2 h h0 h1, Rz_17_22 h h0 h1, Rz_19_2 h h0 h1, Rz_19_22 h h0 h1]
  ring
theorem crossX_t2_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w16 w20 w16 w20 1 (-1) 0 0 1 (-1) 0 0,
    Rz_17_16 h h0 h1, Rz_17_20 h h0 h1, Rz_19_16 h h0 h1, Rz_19_20 h h0 h1]
  ring
theorem crossX_tp0_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w18 w18 w18 w18 1 0 0 0 1 0 0 0,
    Rz_6_18 h h0 h1]
  ring
theorem crossX_tp0_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w4 w8 w4 w8 1 0 0 0 1 1 0 0,
    Rz_6_4 h h0 h1, Rz_6_8 h h0 h1]
  ring
theorem crossX_tp0_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w10 w14 w10 w14 1 0 0 0 (-1) 1 0 0,
    Rz_6_10 h h0 h1, Rz_6_14 h h0 h1]
  ring
theorem crossX_tp0_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w15 w15 w15 w15 1 0 0 0 (-1) 0 0 0,
    Rz_6_15 h h0 h1]
  ring
theorem crossX_tp0_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w5 w7 w5 w7 1 0 0 0 1 (-1) 0 0,
    Rz_6_5 h h0 h1, Rz_6_7 h h0 h1]
  ring
theorem crossX_tp0_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w11 w13 w11 w13 1 0 0 0 (-1) (-1) 0 0,
    Rz_6_11 h h0 h1, Rz_6_13 h h0 h1]
  ring
theorem crossX_tp0_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w3 w3 w3 w3 1 0 0 0 1 0 0 0,
    Rz_6_3 h h0 h1]
  ring
theorem crossX_tp0_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w9 w9 w9 w9 1 0 0 0 1 0 0 0,
    Rz_6_9 h h0 h1]
  ring
theorem crossX_tp0_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w17 w19 w17 w19 1 0 0 0 1 (-1) 0 0,
    Rz_6_17 h h0 h1, Rz_6_19 h h0 h1]
  ring
theorem crossX_tp0_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w4 w8 w4 w8 1 0 0 0 1 (-1) 0 0,
    Rz_6_4 h h0 h1, Rz_6_8 h h0 h1]
  ring
theorem crossX_tp0_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w10 w14 w10 w14 1 0 0 0 1 1 0 0,
    Rz_6_10 h h0 h1, Rz_6_14 h h0 h1]
  ring
theorem crossX_tp0_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w5 w7 w5 w7 1 0 0 0 1 1 0 0,
    Rz_6_5 h h0 h1, Rz_6_7 h h0 h1]
  ring
theorem crossX_tp0_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w11 w13 w11 w13 1 0 0 0 1 (-1) 0 0,
    Rz_6_11 h h0 h1, Rz_6_13 h h0 h1]
  ring
theorem crossX_tp0_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w0 w0 w0 w0 1 0 0 0 1 0 0 0,
    Rz_6_0 h h0 h1]
  ring
theorem crossX_tp0_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w21 w21 w21 w21 1 0 0 0 1 0 0 0,
    Rz_6_21 h h0 h1]
  ring
theorem crossX_tp0_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w1 w23 w1 w23 1 0 0 0 1 1 0 0,
    Rz_6_1 h h0 h1, Rz_6_23 h h0 h1]
  ring
theorem crossX_tp0_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w1 w23 w1 w23 1 0 0 0 1 (-1) 0 0,
    Rz_6_1 h h0 h1, Rz_6_23 h h0 h1]
  ring
theorem crossX_tp0_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w17 w19 w17 w19 1 0 0 0 1 1 0 0,
    Rz_6_17 h h0 h1, Rz_6_19 h h0 h1]
  ring
theorem crossX_tp1_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w18 w18 w18 w18 1 0 0 0 1 0 0 0,
    Rz_12_18 h h0 h1]
  ring
theorem crossX_tp1_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w4 w8 w4 w8 1 0 0 0 1 1 0 0,
    Rz_12_4 h h0 h1, Rz_12_8 h h0 h1]
  ring
theorem crossX_tp1_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w10 w14 w10 w14 1 0 0 0 (-1) 1 0 0,
    Rz_12_10 h h0 h1, Rz_12_14 h h0 h1]
  ring
theorem crossX_tp1_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w15 w15 w15 w15 1 0 0 0 (-1) 0 0 0,
    Rz_12_15 h h0 h1]
  ring
theorem crossX_tp1_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w5 w7 w5 w7 1 0 0 0 1 (-1) 0 0,
    Rz_12_5 h h0 h1, Rz_12_7 h h0 h1]
  ring
theorem crossX_tp1_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w11 w13 w11 w13 1 0 0 0 (-1) (-1) 0 0,
    Rz_12_11 h h0 h1, Rz_12_13 h h0 h1]
  ring
theorem crossX_tp1_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w3 w3 w3 w3 1 0 0 0 1 0 0 0,
    Rz_12_3 h h0 h1]
  ring
theorem crossX_tp1_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w9 w9 w9 w9 1 0 0 0 1 0 0 0,
    Rz_12_9 h h0 h1]
  ring
theorem crossX_tp1_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w17 w19 w17 w19 1 0 0 0 1 (-1) 0 0,
    Rz_12_17 h h0 h1, Rz_12_19 h h0 h1]
  ring
theorem crossX_tp1_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w4 w8 w4 w8 1 0 0 0 1 (-1) 0 0,
    Rz_12_4 h h0 h1, Rz_12_8 h h0 h1]
  ring
theorem crossX_tp1_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w10 w14 w10 w14 1 0 0 0 1 1 0 0,
    Rz_12_10 h h0 h1, Rz_12_14 h h0 h1]
  ring
theorem crossX_tp1_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w5 w7 w5 w7 1 0 0 0 1 1 0 0,
    Rz_12_5 h h0 h1, Rz_12_7 h h0 h1]
  ring
theorem crossX_tp1_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w11 w13 w11 w13 1 0 0 0 1 (-1) 0 0,
    Rz_12_11 h h0 h1, Rz_12_13 h h0 h1]
  ring
theorem crossX_tp1_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w0 w0 w0 w0 1 0 0 0 1 0 0 0,
    Rz_12_0 h h0 h1]
  ring
theorem crossX_tp1_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w21 w21 w21 w21 1 0 0 0 1 0 0 0,
    Rz_12_21 h h0 h1]
  ring
theorem crossX_tp1_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w1 w23 w1 w23 1 0 0 0 1 1 0 0,
    Rz_12_1 h h0 h1, Rz_12_23 h h0 h1]
  ring
theorem crossX_tp1_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w1 w23 w1 w23 1 0 0 0 1 (-1) 0 0,
    Rz_12_1 h h0 h1, Rz_12_23 h h0 h1]
  ring
theorem crossX_tp1_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w17 w19 w17 w19 1 0 0 0 1 1 0 0,
    Rz_12_17 h h0 h1, Rz_12_19 h h0 h1]
  ring
theorem crossX_tp2_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w18 w18 w18 w18 1 1 0 0 1 0 0 0,
    Rz_16_18 h h0 h1, Rz_20_18 h h0 h1]
  ring
theorem crossX_tp2_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w4 w8 w4 w8 1 1 0 0 1 1 0 0,
    Rz_16_4 h h0 h1, Rz_16_8 h h0 h1, Rz_20_4 h h0 h1, Rz_20_8 h h0 h1]
  ring
theorem crossX_tp2_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w10 w14 w10 w14 1 1 0 0 (-1) 1 0 0,
    Rz_16_10 h h0 h1, Rz_16_14 h h0 h1, Rz_20_10 h h0 h1, Rz_20_14 h h0 h1]
  ring
theorem crossX_tp2_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w15 w15 w15 w15 1 1 0 0 (-1) 0 0 0,
    Rz_16_15 h h0 h1, Rz_20_15 h h0 h1]
  ring
theorem crossX_tp2_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w5 w7 w5 w7 1 1 0 0 1 (-1) 0 0,
    Rz_16_5 h h0 h1, Rz_16_7 h h0 h1, Rz_20_5 h h0 h1, Rz_20_7 h h0 h1]
  ring
theorem crossX_tp2_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w11 w13 w11 w13 1 1 0 0 (-1) (-1) 0 0,
    Rz_16_11 h h0 h1, Rz_16_13 h h0 h1, Rz_20_11 h h0 h1, Rz_20_13 h h0 h1]
  ring
theorem crossX_tp2_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w3 w3 w3 w3 1 1 0 0 1 0 0 0,
    Rz_16_3 h h0 h1, Rz_20_3 h h0 h1]
  ring
theorem crossX_tp2_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w9 w9 w9 w9 1 1 0 0 1 0 0 0,
    Rz_16_9 h h0 h1, Rz_20_9 h h0 h1]
  ring
theorem crossX_tp2_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w17 w19 w17 w19 1 1 0 0 1 (-1) 0 0,
    Rz_16_17 h h0 h1, Rz_16_19 h h0 h1, Rz_20_17 h h0 h1, Rz_20_19 h h0 h1]
  ring
theorem crossX_tp2_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w4 w8 w4 w8 1 1 0 0 1 (-1) 0 0,
    Rz_16_4 h h0 h1, Rz_16_8 h h0 h1, Rz_20_4 h h0 h1, Rz_20_8 h h0 h1]
  ring
theorem crossX_tp2_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w10 w14 w10 w14 1 1 0 0 1 1 0 0,
    Rz_16_10 h h0 h1, Rz_16_14 h h0 h1, Rz_20_10 h h0 h1, Rz_20_14 h h0 h1]
  ring
theorem crossX_tp2_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w5 w7 w5 w7 1 1 0 0 1 1 0 0,
    Rz_16_5 h h0 h1, Rz_16_7 h h0 h1, Rz_20_5 h h0 h1, Rz_20_7 h h0 h1]
  ring
theorem crossX_tp2_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w11 w13 w11 w13 1 1 0 0 1 (-1) 0 0,
    Rz_16_11 h h0 h1, Rz_16_13 h h0 h1, Rz_20_11 h h0 h1, Rz_20_13 h h0 h1]
  ring
theorem crossX_tp2_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w0 w0 w0 w0 1 1 0 0 1 0 0 0,
    Rz_16_0 h h0 h1, Rz_20_0 h h0 h1]
  ring
theorem crossX_tp2_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w21 w21 w21 w21 1 1 0 0 1 0 0 0,
    Rz_16_21 h h0 h1, Rz_20_21 h h0 h1]
  ring
theorem crossX_tp2_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w1 w23 w1 w23 1 1 0 0 1 1 0 0,
    Rz_16_1 h h0 h1, Rz_16_23 h h0 h1, Rz_20_1 h h0 h1, Rz_20_23 h h0 h1]
  ring
theorem crossX_tp2_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w1 w23 w1 w23 1 1 0 0 1 (-1) 0 0,
    Rz_16_1 h h0 h1, Rz_16_23 h h0 h1, Rz_20_1 h h0 h1, Rz_20_23 h h0 h1]
  ring
theorem crossX_tp2_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w17 w19 w17 w19 1 1 0 0 1 1 0 0,
    Rz_16_17 h h0 h1, Rz_16_19 h h0 h1, Rz_20_17 h h0 h1, Rz_20_19 h h0 h1]
  ring
theorem crossX_u1_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w15 w15 w15 w15 1 (-1) 0 0 (-1) 0 0 0,
    Rz_4_15 h h0 h1, Rz_8_15 h h0 h1]
  ring
theorem crossX_u1_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w5 w7 w5 w7 1 (-1) 0 0 1 (-1) 0 0,
    Rz_4_5 h h0 h1, Rz_4_7 h h0 h1, Rz_8_5 h h0 h1, Rz_8_7 h h0 h1]
  ring
theorem crossX_u1_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w11 w13 w11 w13 1 (-1) 0 0 (-1) (-1) 0 0,
    Rz_4_11 h h0 h1, Rz_4_13 h h0 h1, Rz_8_11 h h0 h1, Rz_8_13 h h0 h1]
  ring
theorem crossX_u1_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w3 w3 w3 w3 1 (-1) 0 0 1 0 0 0,
    Rz_4_3 h h0 h1, Rz_8_3 h h0 h1]
  ring
theorem crossX_u1_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w9 w9 w9 w9 1 (-1) 0 0 1 0 0 0,
    Rz_4_9 h h0 h1, Rz_8_9 h h0 h1]
  ring
theorem crossX_u1_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w17 w19 w17 w19 1 (-1) 0 0 1 (-1) 0 0,
    Rz_4_17 h h0 h1, Rz_4_19 h h0 h1, Rz_8_17 h h0 h1, Rz_8_19 h h0 h1]
  ring
theorem crossX_u1_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w6 w6 w6 w6 1 (-1) 0 0 1 0 0 0,
    Rz_4_6 h h0 h1, Rz_8_6 h h0 h1]
  ring
theorem crossX_u1_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w12 w12 w12 w12 1 (-1) 0 0 1 0 0 0,
    Rz_4_12 h h0 h1, Rz_8_12 h h0 h1]
  ring
theorem crossX_u1_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w16 w20 w16 w20 1 (-1) 0 0 1 1 0 0,
    Rz_4_16 h h0 h1, Rz_4_20 h h0 h1, Rz_8_16 h h0 h1, Rz_8_20 h h0 h1]
  ring
theorem crossX_u1_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w5 w7 w5 w7 1 (-1) 0 0 1 1 0 0,
    Rz_4_5 h h0 h1, Rz_4_7 h h0 h1, Rz_8_5 h h0 h1, Rz_8_7 h h0 h1]
  ring
theorem crossX_u1_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w11 w13 w11 w13 1 (-1) 0 0 1 (-1) 0 0,
    Rz_4_11 h h0 h1, Rz_4_13 h h0 h1, Rz_8_11 h h0 h1, Rz_8_13 h h0 h1]
  ring
theorem crossX_u1_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w21 w21 w21 w21 1 (-1) 0 0 1 0 0 0,
    Rz_4_21 h h0 h1, Rz_8_21 h h0 h1]
  ring
theorem crossX_u1_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w1 w23 w1 w23 1 (-1) 0 0 1 1 0 0,
    Rz_4_1 h h0 h1, Rz_4_23 h h0 h1, Rz_8_1 h h0 h1, Rz_8_23 h h0 h1]
  ring
theorem crossX_u1_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w1 w23 w1 w23 1 (-1) 0 0 1 (-1) 0 0,
    Rz_4_1 h h0 h1, Rz_4_23 h h0 h1, Rz_8_1 h h0 h1, Rz_8_23 h h0 h1]
  ring
theorem crossX_u1_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w2 w22 w2 w22 1 (-1) 0 0 1 1 0 0,
    Rz_4_2 h h0 h1, Rz_4_22 h h0 h1, Rz_8_2 h h0 h1, Rz_8_22 h h0 h1]
  ring
theorem crossX_u1_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w2 w22 w2 w22 1 (-1) 0 0 1 (-1) 0 0,
    Rz_4_2 h h0 h1, Rz_4_22 h h0 h1, Rz_8_2 h h0 h1, Rz_8_22 h h0 h1]
  ring
theorem crossX_u1_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w17 w19 w17 w19 1 (-1) 0 0 1 1 0 0,
    Rz_4_17 h h0 h1, Rz_4_19 h h0 h1, Rz_8_17 h h0 h1, Rz_8_19 h h0 h1]
  ring
theorem crossX_u1_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w16 w20 w16 w20 1 (-1) 0 0 1 (-1) 0 0,
    Rz_4_16 h h0 h1, Rz_4_20 h h0 h1, Rz_8_16 h h0 h1, Rz_8_20 h h0 h1]
  ring
theorem crossX_v1_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w15 w15 w15 w15 1 1 0 0 (-1) 0 0 0,
    Rz_10_15 h h0 h1, Rz_14_15 h h0 h1]
  ring
theorem crossX_v1_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w5 w7 w5 w7 1 1 0 0 1 (-1) 0 0,
    Rz_10_5 h h0 h1, Rz_10_7 h h0 h1, Rz_14_5 h h0 h1, Rz_14_7 h h0 h1]
  ring
theorem crossX_v1_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w11 w13 w11 w13 1 1 0 0 (-1) (-1) 0 0,
    Rz_10_11 h h0 h1, Rz_10_13 h h0 h1, Rz_14_11 h h0 h1, Rz_14_13 h h0 h1]
  ring
theorem crossX_v1_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w3 w3 w3 w3 1 1 0 0 1 0 0 0,
    Rz_10_3 h h0 h1, Rz_14_3 h h0 h1]
  ring
theorem crossX_v1_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w9 w9 w9 w9 1 1 0 0 1 0 0 0,
    Rz_10_9 h h0 h1, Rz_14_9 h h0 h1]
  ring
theorem crossX_v1_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w17 w19 w17 w19 1 1 0 0 1 (-1) 0 0,
    Rz_10_17 h h0 h1, Rz_10_19 h h0 h1, Rz_14_17 h h0 h1, Rz_14_19 h h0 h1]
  ring
theorem crossX_v1_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w6 w6 w6 w6 1 1 0 0 1 0 0 0,
    Rz_10_6 h h0 h1, Rz_14_6 h h0 h1]
  ring
theorem crossX_v1_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w12 w12 w12 w12 1 1 0 0 1 0 0 0,
    Rz_10_12 h h0 h1, Rz_14_12 h h0 h1]
  ring
theorem crossX_v1_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w16 w20 w16 w20 1 1 0 0 1 1 0 0,
    Rz_10_16 h h0 h1, Rz_10_20 h h0 h1, Rz_14_16 h h0 h1, Rz_14_20 h h0 h1]
  ring
theorem crossX_v1_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w5 w7 w5 w7 1 1 0 0 1 1 0 0,
    Rz_10_5 h h0 h1, Rz_10_7 h h0 h1, Rz_14_5 h h0 h1, Rz_14_7 h h0 h1]
  ring
theorem crossX_v1_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w11 w13 w11 w13 1 1 0 0 1 (-1) 0 0,
    Rz_10_11 h h0 h1, Rz_10_13 h h0 h1, Rz_14_11 h h0 h1, Rz_14_13 h h0 h1]
  ring
theorem crossX_v1_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w21 w21 w21 w21 1 1 0 0 1 0 0 0,
    Rz_10_21 h h0 h1, Rz_14_21 h h0 h1]
  ring
theorem crossX_v1_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w1 w23 w1 w23 1 1 0 0 1 1 0 0,
    Rz_10_1 h h0 h1, Rz_10_23 h h0 h1, Rz_14_1 h h0 h1, Rz_14_23 h h0 h1]
  ring
theorem crossX_v1_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w1 w23 w1 w23 1 1 0 0 1 (-1) 0 0,
    Rz_10_1 h h0 h1, Rz_10_23 h h0 h1, Rz_14_1 h h0 h1, Rz_14_23 h h0 h1]
  ring
theorem crossX_v1_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w2 w22 w2 w22 1 1 0 0 1 1 0 0,
    Rz_10_2 h h0 h1, Rz_10_22 h h0 h1, Rz_14_2 h h0 h1, Rz_14_22 h h0 h1]
  ring
theorem crossX_v1_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w2 w22 w2 w22 1 1 0 0 1 (-1) 0 0,
    Rz_10_2 h h0 h1, Rz_10_22 h h0 h1, Rz_14_2 h h0 h1, Rz_14_22 h h0 h1]
  ring
theorem crossX_v1_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w17 w19 w17 w19 1 1 0 0 1 1 0 0,
    Rz_10_17 h h0 h1, Rz_10_19 h h0 h1, Rz_14_17 h h0 h1, Rz_14_19 h h0 h1]
  ring
theorem crossX_v1_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w16 w20 w16 w20 1 1 0 0 1 (-1) 0 0,
    Rz_10_16 h h0 h1, Rz_10_20 h h0 h1, Rz_14_16 h h0 h1, Rz_14_20 h h0 h1]
  ring
theorem crossX_u2_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w18 w18 w18 w18 1 1 0 0 1 0 0 0,
    Rz_5_18 h h0 h1, Rz_7_18 h h0 h1]
  ring
theorem crossX_u2_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w4 w8 w4 w8 1 1 0 0 1 1 0 0,
    Rz_5_4 h h0 h1, Rz_5_8 h h0 h1, Rz_7_4 h h0 h1, Rz_7_8 h h0 h1]
  ring
theorem crossX_u2_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w10 w14 w10 w14 1 1 0 0 (-1) 1 0 0,
    Rz_5_10 h h0 h1, Rz_5_14 h h0 h1, Rz_7_10 h h0 h1, Rz_7_14 h h0 h1]
  ring
theorem crossX_u2_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w3 w3 w3 w3 1 1 0 0 1 0 0 0,
    Rz_5_3 h h0 h1, Rz_7_3 h h0 h1]
  ring
theorem crossX_u2_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w9 w9 w9 w9 1 1 0 0 1 0 0 0,
    Rz_5_9 h h0 h1, Rz_7_9 h h0 h1]
  ring
theorem crossX_u2_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w17 w19 w17 w19 1 1 0 0 1 (-1) 0 0,
    Rz_5_17 h h0 h1, Rz_5_19 h h0 h1, Rz_7_17 h h0 h1, Rz_7_19 h h0 h1]
  ring
theorem crossX_u2_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w6 w6 w6 w6 1 1 0 0 1 0 0 0,
    Rz_5_6 h h0 h1, Rz_7_6 h h0 h1]
  ring
theorem crossX_u2_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w12 w12 w12 w12 1 1 0 0 1 0 0 0,
    Rz_5_12 h h0 h1, Rz_7_12 h h0 h1]
  ring
theorem crossX_u2_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w16 w20 w16 w20 1 1 0 0 1 1 0 0,
    Rz_5_16 h h0 h1, Rz_5_20 h h0 h1, Rz_7_16 h h0 h1, Rz_7_20 h h0 h1]
  ring
theorem crossX_u2_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w4 w8 w4 w8 1 1 0 0 1 (-1) 0 0,
    Rz_5_4 h h0 h1, Rz_5_8 h h0 h1, Rz_7_4 h h0 h1, Rz_7_8 h h0 h1]
  ring
theorem crossX_u2_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w10 w14 w10 w14 1 1 0 0 1 1 0 0,
    Rz_5_10 h h0 h1, Rz_5_14 h h0 h1, Rz_7_10 h h0 h1, Rz_7_14 h h0 h1]
  ring
theorem crossX_u2_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w0 w0 w0 w0 1 1 0 0 1 0 0 0,
    Rz_5_0 h h0 h1, Rz_7_0 h h0 h1]
  ring
theorem crossX_u2_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w1 w23 w1 w23 1 1 0 0 1 1 0 0,
    Rz_5_1 h h0 h1, Rz_5_23 h h0 h1, Rz_7_1 h h0 h1, Rz_7_23 h h0 h1]
  ring
theorem crossX_u2_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w1 w23 w1 w23 1 1 0 0 1 (-1) 0 0,
    Rz_5_1 h h0 h1, Rz_5_23 h h0 h1, Rz_7_1 h h0 h1, Rz_7_23 h h0 h1]
  ring
theorem crossX_u2_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w2 w22 w2 w22 1 1 0 0 1 1 0 0,
    Rz_5_2 h h0 h1, Rz_5_22 h h0 h1, Rz_7_2 h h0 h1, Rz_7_22 h h0 h1]
  ring
theorem crossX_u2_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w2 w22 w2 w22 1 1 0 0 1 (-1) 0 0,
    Rz_5_2 h h0 h1, Rz_5_22 h h0 h1, Rz_7_2 h h0 h1, Rz_7_22 h h0 h1]
  ring
theorem crossX_u2_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w17 w19 w17 w19 1 1 0 0 1 1 0 0,
    Rz_5_17 h h0 h1, Rz_5_19 h h0 h1, Rz_7_17 h h0 h1, Rz_7_19 h h0 h1]
  ring
theorem crossX_u2_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w16 w20 w16 w20 1 1 0 0 1 (-1) 0 0,
    Rz_5_16 h h0 h1, Rz_5_20 h h0 h1, Rz_7_16 h h0 h1, Rz_7_20 h h0 h1]
  ring
theorem crossX_v2_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w18 w18 w18 w18 1 (-1) 0 0 1 0 0 0,
    Rz_11_18 h h0 h1, Rz_13_18 h h0 h1]
  ring
theorem crossX_v2_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w4 w8 w4 w8 1 (-1) 0 0 1 1 0 0,
    Rz_11_4 h h0 h1, Rz_11_8 h h0 h1, Rz_13_4 h h0 h1, Rz_13_8 h h0 h1]
  ring
theorem crossX_v2_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w10 w14 w10 w14 1 (-1) 0 0 (-1) 1 0 0,
    Rz_11_10 h h0 h1, Rz_11_14 h h0 h1, Rz_13_10 h h0 h1, Rz_13_14 h h0 h1]
  ring
theorem crossX_v2_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w3 w3 w3 w3 1 (-1) 0 0 1 0 0 0,
    Rz_11_3 h h0 h1, Rz_13_3 h h0 h1]
  ring
theorem crossX_v2_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w9 w9 w9 w9 1 (-1) 0 0 1 0 0 0,
    Rz_11_9 h h0 h1, Rz_13_9 h h0 h1]
  ring
theorem crossX_v2_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w17 w19 w17 w19 1 (-1) 0 0 1 (-1) 0 0,
    Rz_11_17 h h0 h1, Rz_11_19 h h0 h1, Rz_13_17 h h0 h1, Rz_13_19 h h0 h1]
  ring
theorem crossX_v2_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w6 w6 w6 w6 1 (-1) 0 0 1 0 0 0,
    Rz_11_6 h h0 h1, Rz_13_6 h h0 h1]
  ring
theorem crossX_v2_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w12 w12 w12 w12 1 (-1) 0 0 1 0 0 0,
    Rz_11_12 h h0 h1, Rz_13_12 h h0 h1]
  ring
theorem crossX_v2_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w16 w20 w16 w20 1 (-1) 0 0 1 1 0 0,
    Rz_11_16 h h0 h1, Rz_11_20 h h0 h1, Rz_13_16 h h0 h1, Rz_13_20 h h0 h1]
  ring
theorem crossX_v2_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w4 w8 w4 w8 1 (-1) 0 0 1 (-1) 0 0,
    Rz_11_4 h h0 h1, Rz_11_8 h h0 h1, Rz_13_4 h h0 h1, Rz_13_8 h h0 h1]
  ring
theorem crossX_v2_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w10 w14 w10 w14 1 (-1) 0 0 1 1 0 0,
    Rz_11_10 h h0 h1, Rz_11_14 h h0 h1, Rz_13_10 h h0 h1, Rz_13_14 h h0 h1]
  ring
theorem crossX_v2_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w0 w0 w0 w0 1 (-1) 0 0 1 0 0 0,
    Rz_11_0 h h0 h1, Rz_13_0 h h0 h1]
  ring
theorem crossX_v2_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w1 w23 w1 w23 1 (-1) 0 0 1 1 0 0,
    Rz_11_1 h h0 h1, Rz_11_23 h h0 h1, Rz_13_1 h h0 h1, Rz_13_23 h h0 h1]
  ring
theorem crossX_v2_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w1 w23 w1 w23 1 (-1) 0 0 1 (-1) 0 0,
    Rz_11_1 h h0 h1, Rz_11_23 h h0 h1, Rz_13_1 h h0 h1, Rz_13_23 h h0 h1]
  ring
theorem crossX_v2_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w2 w22 w2 w22 1 (-1) 0 0 1 1 0 0,
    Rz_11_2 h h0 h1, Rz_11_22 h h0 h1, Rz_13_2 h h0 h1, Rz_13_22 h h0 h1]
  ring
theorem crossX_v2_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w2 w22 w2 w22 1 (-1) 0 0 1 (-1) 0 0,
    Rz_11_2 h h0 h1, Rz_11_22 h h0 h1, Rz_13_2 h h0 h1, Rz_13_22 h h0 h1]
  ring
theorem crossX_v2_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w17 w19 w17 w19 1 (-1) 0 0 1 1 0 0,
    Rz_11_17 h h0 h1, Rz_11_19 h h0 h1, Rz_13_17 h h0 h1, Rz_13_19 h h0 h1]
  ring
theorem crossX_v2_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w16 w20 w16 w20 1 (-1) 0 0 1 (-1) 0 0,
    Rz_11_16 h h0 h1, Rz_11_20 h h0 h1, Rz_13_16 h h0 h1, Rz_13_20 h h0 h1]
  ring
theorem crossX_s0_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w18 w18 w18 w18 1 0 0 0 1 0 0 0,
    Rz_0_18 h h0 h1]
  ring
theorem crossX_s0_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w15 w15 w15 w15 1 0 0 0 (-1) 0 0 0,
    Rz_0_15 h h0 h1]
  ring
theorem crossX_s0_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w5 w7 w5 w7 1 0 0 0 1 (-1) 0 0,
    Rz_0_5 h h0 h1, Rz_0_7 h h0 h1]
  ring
theorem crossX_s0_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w11 w13 w11 w13 1 0 0 0 (-1) (-1) 0 0,
    Rz_0_11 h h0 h1, Rz_0_13 h h0 h1]
  ring
theorem crossX_s0_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w3 w3 w3 w3 1 0 0 0 1 0 0 0,
    Rz_0_3 h h0 h1]
  ring
theorem crossX_s0_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w9 w9 w9 w9 1 0 0 0 1 0 0 0,
    Rz_0_9 h h0 h1]
  ring
theorem crossX_s0_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w17 w19 w17 w19 1 0 0 0 1 (-1) 0 0,
    Rz_0_17 h h0 h1, Rz_0_19 h h0 h1]
  ring
theorem crossX_s0_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w6 w6 w6 w6 1 0 0 0 1 0 0 0,
    Rz_0_6 h h0 h1]
  ring
theorem crossX_s0_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w12 w12 w12 w12 1 0 0 0 1 0 0 0,
    Rz_0_12 h h0 h1]
  ring
theorem crossX_s0_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w16 w20 w16 w20 1 0 0 0 1 1 0 0,
    Rz_0_16 h h0 h1, Rz_0_20 h h0 h1]
  ring
theorem crossX_s0_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w5 w7 w5 w7 1 0 0 0 1 1 0 0,
    Rz_0_5 h h0 h1, Rz_0_7 h h0 h1]
  ring
theorem crossX_s0_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w11 w13 w11 w13 1 0 0 0 1 (-1) 0 0,
    Rz_0_11 h h0 h1, Rz_0_13 h h0 h1]
  ring
theorem crossX_s0_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w21 w21 w21 w21 1 0 0 0 1 0 0 0,
    Rz_0_21 h h0 h1]
  ring
theorem crossX_s0_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w1 w23 w1 w23 1 0 0 0 1 1 0 0,
    Rz_0_1 h h0 h1, Rz_0_23 h h0 h1]
  ring
theorem crossX_s0_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w1 w23 w1 w23 1 0 0 0 1 (-1) 0 0,
    Rz_0_1 h h0 h1, Rz_0_23 h h0 h1]
  ring
theorem crossX_s0_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w2 w22 w2 w22 1 0 0 0 1 1 0 0,
    Rz_0_2 h h0 h1, Rz_0_22 h h0 h1]
  ring
theorem crossX_s0_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w2 w22 w2 w22 1 0 0 0 1 (-1) 0 0,
    Rz_0_2 h h0 h1, Rz_0_22 h h0 h1]
  ring
theorem crossX_s0_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w17 w19 w17 w19 1 0 0 0 1 1 0 0,
    Rz_0_17 h h0 h1, Rz_0_19 h h0 h1]
  ring
theorem crossX_s0_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w16 w20 w16 w20 1 0 0 0 1 (-1) 0 0,
    Rz_0_16 h h0 h1, Rz_0_20 h h0 h1]
  ring
theorem crossX_s21_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w18 w18 w18 w18 1 0 0 0 1 0 0 0,
    Rz_21_18 h h0 h1]
  ring
theorem crossX_s21_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w4 w8 w4 w8 1 0 0 0 1 1 0 0,
    Rz_21_4 h h0 h1, Rz_21_8 h h0 h1]
  ring
theorem crossX_s21_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w10 w14 w10 w14 1 0 0 0 (-1) 1 0 0,
    Rz_21_10 h h0 h1, Rz_21_14 h h0 h1]
  ring
theorem crossX_s21_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w15 w15 w15 w15 1 0 0 0 (-1) 0 0 0,
    Rz_21_15 h h0 h1]
  ring
theorem crossX_s21_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w3 w3 w3 w3 1 0 0 0 1 0 0 0,
    Rz_21_3 h h0 h1]
  ring
theorem crossX_s21_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w9 w9 w9 w9 1 0 0 0 1 0 0 0,
    Rz_21_9 h h0 h1]
  ring
theorem crossX_s21_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w17 w19 w17 w19 1 0 0 0 1 (-1) 0 0,
    Rz_21_17 h h0 h1, Rz_21_19 h h0 h1]
  ring
theorem crossX_s21_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w6 w6 w6 w6 1 0 0 0 1 0 0 0,
    Rz_21_6 h h0 h1]
  ring
theorem crossX_s21_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w12 w12 w12 w12 1 0 0 0 1 0 0 0,
    Rz_21_12 h h0 h1]
  ring
theorem crossX_s21_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w16 w20 w16 w20 1 0 0 0 1 1 0 0,
    Rz_21_16 h h0 h1, Rz_21_20 h h0 h1]
  ring
theorem crossX_s21_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w4 w8 w4 w8 1 0 0 0 1 (-1) 0 0,
    Rz_21_4 h h0 h1, Rz_21_8 h h0 h1]
  ring
theorem crossX_s21_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w10 w14 w10 w14 1 0 0 0 1 1 0 0,
    Rz_21_10 h h0 h1, Rz_21_14 h h0 h1]
  ring
theorem crossX_s21_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w0 w0 w0 w0 1 0 0 0 1 0 0 0,
    Rz_21_0 h h0 h1]
  ring
theorem crossX_s21_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w1 w23 w1 w23 1 0 0 0 1 1 0 0,
    Rz_21_1 h h0 h1, Rz_21_23 h h0 h1]
  ring
theorem crossX_s21_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w1 w23 w1 w23 1 0 0 0 1 (-1) 0 0,
    Rz_21_1 h h0 h1, Rz_21_23 h h0 h1]
  ring
theorem crossX_s21_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w2 w22 w2 w22 1 0 0 0 1 1 0 0,
    Rz_21_2 h h0 h1, Rz_21_22 h h0 h1]
  ring
theorem crossX_s21_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w2 w22 w2 w22 1 0 0 0 1 (-1) 0 0,
    Rz_21_2 h h0 h1, Rz_21_22 h h0 h1]
  ring
theorem crossX_s21_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w17 w19 w17 w19 1 0 0 0 1 1 0 0,
    Rz_21_17 h h0 h1, Rz_21_19 h h0 h1]
  ring
theorem crossX_s21_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w16 w20 w16 w20 1 0 0 0 1 (-1) 0 0,
    Rz_21_16 h h0 h1, Rz_21_20 h h0 h1]
  ring
theorem crossX_ap_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w18 w18 w18 w18 1 1 0 0 1 0 0 0,
    Rz_1_18 h h0 h1, Rz_23_18 h h0 h1]
  ring
theorem crossX_ap_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w4 w8 w4 w8 1 1 0 0 1 1 0 0,
    Rz_1_4 h h0 h1, Rz_1_8 h h0 h1, Rz_23_4 h h0 h1, Rz_23_8 h h0 h1]
  ring
theorem crossX_ap_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w10 w14 w10 w14 1 1 0 0 (-1) 1 0 0,
    Rz_1_10 h h0 h1, Rz_1_14 h h0 h1, Rz_23_10 h h0 h1, Rz_23_14 h h0 h1]
  ring
theorem crossX_ap_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w15 w15 w15 w15 1 1 0 0 (-1) 0 0 0,
    Rz_1_15 h h0 h1, Rz_23_15 h h0 h1]
  ring
theorem crossX_ap_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w5 w7 w5 w7 1 1 0 0 1 (-1) 0 0,
    Rz_1_5 h h0 h1, Rz_1_7 h h0 h1, Rz_23_5 h h0 h1, Rz_23_7 h h0 h1]
  ring
theorem crossX_ap_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w11 w13 w11 w13 1 1 0 0 (-1) (-1) 0 0,
    Rz_1_11 h h0 h1, Rz_1_13 h h0 h1, Rz_23_11 h h0 h1, Rz_23_13 h h0 h1]
  ring
theorem crossX_ap_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w6 w6 w6 w6 1 1 0 0 1 0 0 0,
    Rz_1_6 h h0 h1, Rz_23_6 h h0 h1]
  ring
theorem crossX_ap_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w12 w12 w12 w12 1 1 0 0 1 0 0 0,
    Rz_1_12 h h0 h1, Rz_23_12 h h0 h1]
  ring
theorem crossX_ap_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w16 w20 w16 w20 1 1 0 0 1 1 0 0,
    Rz_1_16 h h0 h1, Rz_1_20 h h0 h1, Rz_23_16 h h0 h1, Rz_23_20 h h0 h1]
  ring
theorem crossX_ap_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w4 w8 w4 w8 1 1 0 0 1 (-1) 0 0,
    Rz_1_4 h h0 h1, Rz_1_8 h h0 h1, Rz_23_4 h h0 h1, Rz_23_8 h h0 h1]
  ring
theorem crossX_ap_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w10 w14 w10 w14 1 1 0 0 1 1 0 0,
    Rz_1_10 h h0 h1, Rz_1_14 h h0 h1, Rz_23_10 h h0 h1, Rz_23_14 h h0 h1]
  ring
theorem crossX_ap_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w5 w7 w5 w7 1 1 0 0 1 1 0 0,
    Rz_1_5 h h0 h1, Rz_1_7 h h0 h1, Rz_23_5 h h0 h1, Rz_23_7 h h0 h1]
  ring
theorem crossX_ap_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w11 w13 w11 w13 1 1 0 0 1 (-1) 0 0,
    Rz_1_11 h h0 h1, Rz_1_13 h h0 h1, Rz_23_11 h h0 h1, Rz_23_13 h h0 h1]
  ring
theorem crossX_ap_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w0 w0 w0 w0 1 1 0 0 1 0 0 0,
    Rz_1_0 h h0 h1, Rz_23_0 h h0 h1]
  ring
theorem crossX_ap_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w21 w21 w21 w21 1 1 0 0 1 0 0 0,
    Rz_1_21 h h0 h1, Rz_23_21 h h0 h1]
  ring
theorem crossX_ap_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w2 w22 w2 w22 1 1 0 0 1 1 0 0,
    Rz_1_2 h h0 h1, Rz_1_22 h h0 h1, Rz_23_2 h h0 h1, Rz_23_22 h h0 h1]
  ring
theorem crossX_ap_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w2 w22 w2 w22 1 1 0 0 1 (-1) 0 0,
    Rz_1_2 h h0 h1, Rz_1_22 h h0 h1, Rz_23_2 h h0 h1, Rz_23_22 h h0 h1]
  ring
theorem crossX_ap_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w16 w20 w16 w20 1 1 0 0 1 (-1) 0 0,
    Rz_1_16 h h0 h1, Rz_1_20 h h0 h1, Rz_23_16 h h0 h1, Rz_23_20 h h0 h1]
  ring
theorem crossX_am_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w18 w18 w18 w18 1 (-1) 0 0 1 0 0 0,
    Rz_1_18 h h0 h1, Rz_23_18 h h0 h1]
  ring
theorem crossX_am_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w4 w8 w4 w8 1 (-1) 0 0 1 1 0 0,
    Rz_1_4 h h0 h1, Rz_1_8 h h0 h1, Rz_23_4 h h0 h1, Rz_23_8 h h0 h1]
  ring
theorem crossX_am_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w10 w14 w10 w14 1 (-1) 0 0 (-1) 1 0 0,
    Rz_1_10 h h0 h1, Rz_1_14 h h0 h1, Rz_23_10 h h0 h1, Rz_23_14 h h0 h1]
  ring
theorem crossX_am_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w15 w15 w15 w15 1 (-1) 0 0 (-1) 0 0 0,
    Rz_1_15 h h0 h1, Rz_23_15 h h0 h1]
  ring
theorem crossX_am_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w5 w7 w5 w7 1 (-1) 0 0 1 (-1) 0 0,
    Rz_1_5 h h0 h1, Rz_1_7 h h0 h1, Rz_23_5 h h0 h1, Rz_23_7 h h0 h1]
  ring
theorem crossX_am_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w11 w13 w11 w13 1 (-1) 0 0 (-1) (-1) 0 0,
    Rz_1_11 h h0 h1, Rz_1_13 h h0 h1, Rz_23_11 h h0 h1, Rz_23_13 h h0 h1]
  ring
theorem crossX_am_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w6 w6 w6 w6 1 (-1) 0 0 1 0 0 0,
    Rz_1_6 h h0 h1, Rz_23_6 h h0 h1]
  ring
theorem crossX_am_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w12 w12 w12 w12 1 (-1) 0 0 1 0 0 0,
    Rz_1_12 h h0 h1, Rz_23_12 h h0 h1]
  ring
theorem crossX_am_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w16 w20 w16 w20 1 (-1) 0 0 1 1 0 0,
    Rz_1_16 h h0 h1, Rz_1_20 h h0 h1, Rz_23_16 h h0 h1, Rz_23_20 h h0 h1]
  ring
theorem crossX_am_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w4 w8 w4 w8 1 (-1) 0 0 1 (-1) 0 0,
    Rz_1_4 h h0 h1, Rz_1_8 h h0 h1, Rz_23_4 h h0 h1, Rz_23_8 h h0 h1]
  ring
theorem crossX_am_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w10 w14 w10 w14 1 (-1) 0 0 1 1 0 0,
    Rz_1_10 h h0 h1, Rz_1_14 h h0 h1, Rz_23_10 h h0 h1, Rz_23_14 h h0 h1]
  ring
theorem crossX_am_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w5 w7 w5 w7 1 (-1) 0 0 1 1 0 0,
    Rz_1_5 h h0 h1, Rz_1_7 h h0 h1, Rz_23_5 h h0 h1, Rz_23_7 h h0 h1]
  ring
theorem crossX_am_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w11 w13 w11 w13 1 (-1) 0 0 1 (-1) 0 0,
    Rz_1_11 h h0 h1, Rz_1_13 h h0 h1, Rz_23_11 h h0 h1, Rz_23_13 h h0 h1]
  ring
theorem crossX_am_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w0 w0 w0 w0 1 (-1) 0 0 1 0 0 0,
    Rz_1_0 h h0 h1, Rz_23_0 h h0 h1]
  ring
theorem crossX_am_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w21 w21 w21 w21 1 (-1) 0 0 1 0 0 0,
    Rz_1_21 h h0 h1, Rz_23_21 h h0 h1]
  ring
theorem crossX_am_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w2 w22 w2 w22 1 (-1) 0 0 1 1 0 0,
    Rz_1_2 h h0 h1, Rz_1_22 h h0 h1, Rz_23_2 h h0 h1, Rz_23_22 h h0 h1]
  ring
theorem crossX_am_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w2 w22 w2 w22 1 (-1) 0 0 1 (-1) 0 0,
    Rz_1_2 h h0 h1, Rz_1_22 h h0 h1, Rz_23_2 h h0 h1, Rz_23_22 h h0 h1]
  ring
theorem crossX_am_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w16 w20 w16 w20 1 (-1) 0 0 1 (-1) 0 0,
    Rz_1_16 h h0 h1, Rz_1_20 h h0 h1, Rz_23_16 h h0 h1, Rz_23_20 h h0 h1]
  ring
theorem crossX_bp_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w18 w18 w18 w18 1 1 0 0 1 0 0 0,
    Rz_2_18 h h0 h1, Rz_22_18 h h0 h1]
  ring
theorem crossX_bp_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w4 w8 w4 w8 1 1 0 0 1 1 0 0,
    Rz_2_4 h h0 h1, Rz_2_8 h h0 h1, Rz_22_4 h h0 h1, Rz_22_8 h h0 h1]
  ring
theorem crossX_bp_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w10 w14 w10 w14 1 1 0 0 (-1) 1 0 0,
    Rz_2_10 h h0 h1, Rz_2_14 h h0 h1, Rz_22_10 h h0 h1, Rz_22_14 h h0 h1]
  ring
theorem crossX_bp_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w15 w15 w15 w15 1 1 0 0 (-1) 0 0 0,
    Rz_2_15 h h0 h1, Rz_22_15 h h0 h1]
  ring
theorem crossX_bp_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w5 w7 w5 w7 1 1 0 0 1 (-1) 0 0,
    Rz_2_5 h h0 h1, Rz_2_7 h h0 h1, Rz_22_5 h h0 h1, Rz_22_7 h h0 h1]
  ring
theorem crossX_bp_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w11 w13 w11 w13 1 1 0 0 (-1) (-1) 0 0,
    Rz_2_11 h h0 h1, Rz_2_13 h h0 h1, Rz_22_11 h h0 h1, Rz_22_13 h h0 h1]
  ring
theorem crossX_bp_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w3 w3 w3 w3 1 1 0 0 1 0 0 0,
    Rz_2_3 h h0 h1, Rz_22_3 h h0 h1]
  ring
theorem crossX_bp_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w9 w9 w9 w9 1 1 0 0 1 0 0 0,
    Rz_2_9 h h0 h1, Rz_22_9 h h0 h1]
  ring
theorem crossX_bp_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w17 w19 w17 w19 1 1 0 0 1 (-1) 0 0,
    Rz_2_17 h h0 h1, Rz_2_19 h h0 h1, Rz_22_17 h h0 h1, Rz_22_19 h h0 h1]
  ring
theorem crossX_bp_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w4 w8 w4 w8 1 1 0 0 1 (-1) 0 0,
    Rz_2_4 h h0 h1, Rz_2_8 h h0 h1, Rz_22_4 h h0 h1, Rz_22_8 h h0 h1]
  ring
theorem crossX_bp_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w10 w14 w10 w14 1 1 0 0 1 1 0 0,
    Rz_2_10 h h0 h1, Rz_2_14 h h0 h1, Rz_22_10 h h0 h1, Rz_22_14 h h0 h1]
  ring
theorem crossX_bp_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w5 w7 w5 w7 1 1 0 0 1 1 0 0,
    Rz_2_5 h h0 h1, Rz_2_7 h h0 h1, Rz_22_5 h h0 h1, Rz_22_7 h h0 h1]
  ring
theorem crossX_bp_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w11 w13 w11 w13 1 1 0 0 1 (-1) 0 0,
    Rz_2_11 h h0 h1, Rz_2_13 h h0 h1, Rz_22_11 h h0 h1, Rz_22_13 h h0 h1]
  ring
theorem crossX_bp_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w0 w0 w0 w0 1 1 0 0 1 0 0 0,
    Rz_2_0 h h0 h1, Rz_22_0 h h0 h1]
  ring
theorem crossX_bp_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w21 w21 w21 w21 1 1 0 0 1 0 0 0,
    Rz_2_21 h h0 h1, Rz_22_21 h h0 h1]
  ring
theorem crossX_bp_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w1 w23 w1 w23 1 1 0 0 1 1 0 0,
    Rz_2_1 h h0 h1, Rz_2_23 h h0 h1, Rz_22_1 h h0 h1, Rz_22_23 h h0 h1]
  ring
theorem crossX_bp_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w1 w23 w1 w23 1 1 0 0 1 (-1) 0 0,
    Rz_2_1 h h0 h1, Rz_2_23 h h0 h1, Rz_22_1 h h0 h1, Rz_22_23 h h0 h1]
  ring
theorem crossX_bp_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w17 w19 w17 w19 1 1 0 0 1 1 0 0,
    Rz_2_17 h h0 h1, Rz_2_19 h h0 h1, Rz_22_17 h h0 h1, Rz_22_19 h h0 h1]
  ring
theorem crossX_bm_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w18 w18 w18 w18 1 (-1) 0 0 1 0 0 0,
    Rz_2_18 h h0 h1, Rz_22_18 h h0 h1]
  ring
theorem crossX_bm_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w4 w8 w4 w8 1 (-1) 0 0 1 1 0 0,
    Rz_2_4 h h0 h1, Rz_2_8 h h0 h1, Rz_22_4 h h0 h1, Rz_22_8 h h0 h1]
  ring
theorem crossX_bm_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w10 w14 w10 w14 1 (-1) 0 0 (-1) 1 0 0,
    Rz_2_10 h h0 h1, Rz_2_14 h h0 h1, Rz_22_10 h h0 h1, Rz_22_14 h h0 h1]
  ring
theorem crossX_bm_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w15 w15 w15 w15 1 (-1) 0 0 (-1) 0 0 0,
    Rz_2_15 h h0 h1, Rz_22_15 h h0 h1]
  ring
theorem crossX_bm_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w5 w7 w5 w7 1 (-1) 0 0 1 (-1) 0 0,
    Rz_2_5 h h0 h1, Rz_2_7 h h0 h1, Rz_22_5 h h0 h1, Rz_22_7 h h0 h1]
  ring
theorem crossX_bm_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w11 w13 w11 w13 1 (-1) 0 0 (-1) (-1) 0 0,
    Rz_2_11 h h0 h1, Rz_2_13 h h0 h1, Rz_22_11 h h0 h1, Rz_22_13 h h0 h1]
  ring
theorem crossX_bm_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w3 w3 w3 w3 1 (-1) 0 0 1 0 0 0,
    Rz_2_3 h h0 h1, Rz_22_3 h h0 h1]
  ring
theorem crossX_bm_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w9 w9 w9 w9 1 (-1) 0 0 1 0 0 0,
    Rz_2_9 h h0 h1, Rz_22_9 h h0 h1]
  ring
theorem crossX_bm_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w17 w19 w17 w19 1 (-1) 0 0 1 (-1) 0 0,
    Rz_2_17 h h0 h1, Rz_2_19 h h0 h1, Rz_22_17 h h0 h1, Rz_22_19 h h0 h1]
  ring
theorem crossX_bm_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w4 w8 w4 w8 1 (-1) 0 0 1 (-1) 0 0,
    Rz_2_4 h h0 h1, Rz_2_8 h h0 h1, Rz_22_4 h h0 h1, Rz_22_8 h h0 h1]
  ring
theorem crossX_bm_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w10 w14 w10 w14 1 (-1) 0 0 1 1 0 0,
    Rz_2_10 h h0 h1, Rz_2_14 h h0 h1, Rz_22_10 h h0 h1, Rz_22_14 h h0 h1]
  ring
theorem crossX_bm_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w5 w7 w5 w7 1 (-1) 0 0 1 1 0 0,
    Rz_2_5 h h0 h1, Rz_2_7 h h0 h1, Rz_22_5 h h0 h1, Rz_22_7 h h0 h1]
  ring
theorem crossX_bm_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w11 w13 w11 w13 1 (-1) 0 0 1 (-1) 0 0,
    Rz_2_11 h h0 h1, Rz_2_13 h h0 h1, Rz_22_11 h h0 h1, Rz_22_13 h h0 h1]
  ring
theorem crossX_bm_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w0 w0 w0 w0 1 (-1) 0 0 1 0 0 0,
    Rz_2_0 h h0 h1, Rz_22_0 h h0 h1]
  ring
theorem crossX_bm_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w21 w21 w21 w21 1 (-1) 0 0 1 0 0 0,
    Rz_2_21 h h0 h1, Rz_22_21 h h0 h1]
  ring
theorem crossX_bm_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w1 w23 w1 w23 1 (-1) 0 0 1 1 0 0,
    Rz_2_1 h h0 h1, Rz_2_23 h h0 h1, Rz_22_1 h h0 h1, Rz_22_23 h h0 h1]
  ring
theorem crossX_bm_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w1 w23 w1 w23 1 (-1) 0 0 1 (-1) 0 0,
    Rz_2_1 h h0 h1, Rz_2_23 h h0 h1, Rz_22_1 h h0 h1, Rz_22_23 h h0 h1]
  ring
theorem crossX_bm_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w17 w19 w17 w19 1 (-1) 0 0 1 1 0 0,
    Rz_2_17 h h0 h1, Rz_2_19 h h0 h1, Rz_22_17 h h0 h1, Rz_22_19 h h0 h1]
  ring
theorem crossX_ga_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w18 w18 w18 w18 1 1 0 0 1 0 0 0,
    Rz_17_18 h h0 h1, Rz_19_18 h h0 h1]
  ring
theorem crossX_ga_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w4 w8 w4 w8 1 1 0 0 1 1 0 0,
    Rz_17_4 h h0 h1, Rz_17_8 h h0 h1, Rz_19_4 h h0 h1, Rz_19_8 h h0 h1]
  ring
theorem crossX_ga_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w10 w14 w10 w14 1 1 0 0 (-1) 1 0 0,
    Rz_17_10 h h0 h1, Rz_17_14 h h0 h1, Rz_19_10 h h0 h1, Rz_19_14 h h0 h1]
  ring
theorem crossX_ga_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w15 w15 w15 w15 1 1 0 0 (-1) 0 0 0,
    Rz_17_15 h h0 h1, Rz_19_15 h h0 h1]
  ring
theorem crossX_ga_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w5 w7 w5 w7 1 1 0 0 1 (-1) 0 0,
    Rz_17_5 h h0 h1, Rz_17_7 h h0 h1, Rz_19_5 h h0 h1, Rz_19_7 h h0 h1]
  ring
theorem crossX_ga_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w11 w13 w11 w13 1 1 0 0 (-1) (-1) 0 0,
    Rz_17_11 h h0 h1, Rz_17_13 h h0 h1, Rz_19_11 h h0 h1, Rz_19_13 h h0 h1]
  ring
theorem crossX_ga_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w6 w6 w6 w6 1 1 0 0 1 0 0 0,
    Rz_17_6 h h0 h1, Rz_19_6 h h0 h1]
  ring
theorem crossX_ga_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w12 w12 w12 w12 1 1 0 0 1 0 0 0,
    Rz_17_12 h h0 h1, Rz_19_12 h h0 h1]
  ring
theorem crossX_ga_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w16 w20 w16 w20 1 1 0 0 1 1 0 0,
    Rz_17_16 h h0 h1, Rz_17_20 h h0 h1, Rz_19_16 h h0 h1, Rz_19_20 h h0 h1]
  ring
theorem crossX_ga_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w4 w8 w4 w8 1 1 0 0 1 (-1) 0 0,
    Rz_17_4 h h0 h1, Rz_17_8 h h0 h1, Rz_19_4 h h0 h1, Rz_19_8 h h0 h1]
  ring
theorem crossX_ga_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w10 w14 w10 w14 1 1 0 0 1 1 0 0,
    Rz_17_10 h h0 h1, Rz_17_14 h h0 h1, Rz_19_10 h h0 h1, Rz_19_14 h h0 h1]
  ring
theorem crossX_ga_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w5 w7 w5 w7 1 1 0 0 1 1 0 0,
    Rz_17_5 h h0 h1, Rz_17_7 h h0 h1, Rz_19_5 h h0 h1, Rz_19_7 h h0 h1]
  ring
theorem crossX_ga_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w11 w13 w11 w13 1 1 0 0 1 (-1) 0 0,
    Rz_17_11 h h0 h1, Rz_17_13 h h0 h1, Rz_19_11 h h0 h1, Rz_19_13 h h0 h1]
  ring
theorem crossX_ga_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w0 w0 w0 w0 1 1 0 0 1 0 0 0,
    Rz_17_0 h h0 h1, Rz_19_0 h h0 h1]
  ring
theorem crossX_ga_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w21 w21 w21 w21 1 1 0 0 1 0 0 0,
    Rz_17_21 h h0 h1, Rz_19_21 h h0 h1]
  ring
theorem crossX_ga_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w2 w22 w2 w22 1 1 0 0 1 1 0 0,
    Rz_17_2 h h0 h1, Rz_17_22 h h0 h1, Rz_19_2 h h0 h1, Rz_19_22 h h0 h1]
  ring
theorem crossX_ga_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w2 w22 w2 w22 1 1 0 0 1 (-1) 0 0,
    Rz_17_2 h h0 h1, Rz_17_22 h h0 h1, Rz_19_2 h h0 h1, Rz_19_22 h h0 h1]
  ring
theorem crossX_ga_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w16 w20 w16 w20 1 1 0 0 1 (-1) 0 0,
    Rz_17_16 h h0 h1, Rz_17_20 h h0 h1, Rz_19_16 h h0 h1, Rz_19_20 h h0 h1]
  ring
theorem crossX_de_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w18 w18 w18 w18 1 (-1) 0 0 1 0 0 0,
    Rz_16_18 h h0 h1, Rz_20_18 h h0 h1]
  ring
theorem crossX_de_a1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w4 w8 w4 w8 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w4 w8 w4 w8 1 (-1) 0 0 1 1 0 0,
    Rz_16_4 h h0 h1, Rz_16_8 h h0 h1, Rz_20_4 h h0 h1, Rz_20_8 h h0 h1]
  ring
theorem crossX_de_a2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w10 w14 w10 w14 (-1) 1 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w10 w14 w10 w14 1 (-1) 0 0 (-1) 1 0 0,
    Rz_16_10 h h0 h1, Rz_16_14 h h0 h1, Rz_20_10 h h0 h1, Rz_20_14 h h0 h1]
  ring
theorem crossX_de_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w15 w15 w15 w15 1 (-1) 0 0 (-1) 0 0 0,
    Rz_16_15 h h0 h1, Rz_20_15 h h0 h1]
  ring
theorem crossX_de_b1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w5 w7 w5 w7 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w5 w7 w5 w7 1 (-1) 0 0 1 (-1) 0 0,
    Rz_16_5 h h0 h1, Rz_16_7 h h0 h1, Rz_20_5 h h0 h1, Rz_20_7 h h0 h1]
  ring
theorem crossX_de_b2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w11 w13 w11 w13 (-1) (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w11 w13 w11 w13 1 (-1) 0 0 (-1) (-1) 0 0,
    Rz_16_11 h h0 h1, Rz_16_13 h h0 h1, Rz_20_11 h h0 h1, Rz_20_13 h h0 h1]
  ring
theorem crossX_de_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w3 w3 w3 w3 1 (-1) 0 0 1 0 0 0,
    Rz_16_3 h h0 h1, Rz_20_3 h h0 h1]
  ring
theorem crossX_de_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w9 w9 w9 w9 1 (-1) 0 0 1 0 0 0,
    Rz_16_9 h h0 h1, Rz_20_9 h h0 h1]
  ring
theorem crossX_de_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w17 w19 w17 w19 1 (-1) 0 0 1 (-1) 0 0,
    Rz_16_17 h h0 h1, Rz_16_19 h h0 h1, Rz_20_17 h h0 h1, Rz_20_19 h h0 h1]
  ring
theorem crossX_de_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w4 w8 w4 w8 1 (-1) 0 0 1 (-1) 0 0,
    Rz_16_4 h h0 h1, Rz_16_8 h h0 h1, Rz_20_4 h h0 h1, Rz_20_8 h h0 h1]
  ring
theorem crossX_de_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w10 w14 w10 w14 1 (-1) 0 0 1 1 0 0,
    Rz_16_10 h h0 h1, Rz_16_14 h h0 h1, Rz_20_10 h h0 h1, Rz_20_14 h h0 h1]
  ring
theorem crossX_de_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w5 w7 w5 w7 1 (-1) 0 0 1 1 0 0,
    Rz_16_5 h h0 h1, Rz_16_7 h h0 h1, Rz_20_5 h h0 h1, Rz_20_7 h h0 h1]
  ring
theorem crossX_de_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w11 w13 w11 w13 1 (-1) 0 0 1 (-1) 0 0,
    Rz_16_11 h h0 h1, Rz_16_13 h h0 h1, Rz_20_11 h h0 h1, Rz_20_13 h h0 h1]
  ring
theorem crossX_de_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w0 w0 w0 w0 1 (-1) 0 0 1 0 0 0,
    Rz_16_0 h h0 h1, Rz_20_0 h h0 h1]
  ring
theorem crossX_de_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w21 w21 w21 w21 1 (-1) 0 0 1 0 0 0,
    Rz_16_21 h h0 h1, Rz_20_21 h h0 h1]
  ring
theorem crossX_de_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w1 w23 w1 w23 1 (-1) 0 0 1 1 0 0,
    Rz_16_1 h h0 h1, Rz_16_23 h h0 h1, Rz_20_1 h h0 h1, Rz_20_23 h h0 h1]
  ring
theorem crossX_de_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w1 w23 w1 w23 1 (-1) 0 0 1 (-1) 0 0,
    Rz_16_1 h h0 h1, Rz_16_23 h h0 h1, Rz_20_1 h h0 h1, Rz_20_23 h h0 h1]
  ring
theorem crossX_de_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w17 w19 w17 w19 1 (-1) 0 0 1 1 0 0,
    Rz_16_17 h h0 h1, Rz_16_19 h h0 h1, Rz_20_17 h h0 h1, Rz_20_19 h h0 h1]
  ring

end KWCrossZero016
