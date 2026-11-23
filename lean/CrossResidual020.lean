/-
Job zero-cross-residual-020 -- `CrossResidual020`: the THIRTY-TWO ordered
cross-block pairings of clause X that review016 `coverage.json` records as
residual (492 of the 524 ordered pairs were exported there; these are the rest).

Objects are the ACCEPTED ones: the signed `Fin 24` column basis of `Basis016`
(re-encoded here exactly as `CrossZeroPairings016`/`CrossZeroCurve016` encode it,
as a four-support `quad012`), the accepted derivative-defined matrix `R096` of
the 096/098 chain, and the accepted sparse contraction
`KWRawBlocks016.B012_quad_cross`.  Every raw entry value is quoted from the
accepted `Rv_i_j` table of `CrossZeroCurve016`; no new matrix, no numerical
substitute, no new entry value is introduced.

Mechanism (the change from 016's blanket route): the two curve atoms are
isolated FIRST as `Ycurve` and `Zcurve`, each closed with an explicit,
demonstrated-nonzero denominator clearing and an EXACT `linear_combination`
multiplier.  Every residual pairing then closes either by `ring` alone (the 22
whose raw entries cancel identically, with no curve relation used) or by a
deterministic rational `linear_combination` of `Ycurve` and `Zcurve` (the 10
genuine curve cancellations).  No `first | ...` multiplier search is used.

Domain is the actual open interval `0 < h < 1` throughout.  Nothing here is a
sign, positivity or physical claim.
-/
import CrossZeroCurve016

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWCrossResidual020

open KWZeroRaw012 KWPhysK2096 KWRawBlocks016 KWCrossZero016

/-! ## 0.  The two curve atoms

Both are the curve relation `sq096 h ^ 2 = 1 - h ^ 2` divided by an explicitly
nonzero monomial.  `Y = (h^2 + s^2 - 1)/(h s)` and `Z = h (h^2 + s^2 - 1)/s^3`. -/

/-- Curve atom `Y`. -/
theorem Ycurve (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  field_simp
  linear_combination (h * sq096 h) * hs

/-- Curve atom `Z`. -/
theorem Zcurve (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 = 0 := by
  have hs : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hhne : h ≠ 0 := ne_of_gt h0
  field_simp
  linear_combination (h * sq096 h ^ 4) * hs

/-! ## 1.  The thirty-two residual ordered cross-block pairings -/

/-- Residual `crossC_a0_s0`: ordered pairing of block column `a0` against `s0`.
curve cancellation: the four raw entries sum to 1Z. -/
theorem crossR_a0_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w0 w0 w0 w0 1 0 0 0 1 0 0 0,
    Rv_18_0 h h0 h1]
  linear_combination (1 : ℝ) * Zcurve h h0 h1
/-- Residual `crossC_a0_u1`: ordered pairing of block column `a0` against `u1`.
entry-level cancellation (no curve relation used). -/
theorem crossR_a0_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w18 w18 w18 w18 w4 w8 w4 w8 1 0 0 0 1 (-1) 0 0,
    Rv_18_4 h h0 h1, Rv_18_8 h h0 h1]
  ring
/-- Residual `crossC_am_ga`: ordered pairing of block column `am` against `ga`.
curve cancellation: the four raw entries sum to 2Y. -/
theorem crossR_am_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w17 w19 w17 w19 1 (-1) 0 0 1 1 0 0,
    Rv_1_17 h h0 h1, Rv_1_19 h h0 h1, Rv_23_17 h h0 h1, Rv_23_19 h h0 h1]
  linear_combination (2 : ℝ) * Ycurve h h0 h1
/-- Residual `crossC_am_t1`: ordered pairing of block column `am` against `t1`.
entry-level cancellation (no curve relation used). -/
theorem crossR_am_t1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
      (quad012 w9 w9 w9 w9 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w9 w9 w9 w9 1 (-1) 0 0 1 0 0 0,
    Rv_1_9 h h0 h1, Rv_23_9 h h0 h1]
  ring
/-- Residual `crossC_ap_t2`: ordered pairing of block column `ap` against `t2`.
curve cancellation: the four raw entries sum to 2Y. -/
theorem crossR_ap_t2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
      (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w1 w23 w1 w23 w17 w19 w17 w19 1 1 0 0 1 (-1) 0 0,
    Rv_1_17 h h0 h1, Rv_1_19 h h0 h1, Rv_23_17 h h0 h1, Rv_23_19 h h0 h1]
  linear_combination (2 : ℝ) * Ycurve h h0 h1
/-- Residual `crossC_b0_s21`: ordered pairing of block column `b0` against `s21`.
curve cancellation: the four raw entries sum to 1Z. -/
theorem crossR_b0_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w21 w21 w21 w21 (-1) 0 0 0 1 0 0 0,
    Rv_15_21 h h0 h1]
  linear_combination (1 : ℝ) * Zcurve h h0 h1
/-- Residual `crossC_b0_u2`: ordered pairing of block column `b0` against `u2`.
entry-level cancellation (no curve relation used). -/
theorem crossR_b0_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w5 w7 w5 w7 (-1) 0 0 0 1 1 0 0,
    Rv_15_5 h h0 h1, Rv_15_7 h h0 h1]
  ring
/-- Residual `crossC_b0_v2`: ordered pairing of block column `b0` against `v2`.
entry-level cancellation (no curve relation used). -/
theorem crossR_b0_v2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
      (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w15 w15 w15 w15 w11 w13 w11 w13 (-1) 0 0 0 1 (-1) 0 0,
    Rv_15_11 h h0 h1, Rv_15_13 h h0 h1]
  ring
/-- Residual `crossC_bm_tp2`: ordered pairing of block column `bm` against `tp2`.
curve cancellation: the four raw entries sum to -2Y. -/
theorem crossR_bm_tp2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
      (quad012 w16 w20 w16 w20 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w16 w20 w16 w20 1 (-1) 0 0 1 1 0 0,
    Rv_2_16 h h0 h1, Rv_2_20 h h0 h1, Rv_22_16 h h0 h1, Rv_22_20 h h0 h1]
  linear_combination (-2 : ℝ) * Ycurve h h0 h1
/-- Residual `crossC_bp_de`: ordered pairing of block column `bp` against `de`.
curve cancellation: the four raw entries sum to -2Y. -/
theorem crossR_bp_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w16 w20 w16 w20 1 1 0 0 1 (-1) 0 0,
    Rv_2_16 h h0 h1, Rv_2_20 h h0 h1, Rv_22_16 h h0 h1, Rv_22_20 h h0 h1]
  linear_combination (-2 : ℝ) * Ycurve h h0 h1
/-- Residual `crossC_bp_tp0`: ordered pairing of block column `bp` against `tp0`.
entry-level cancellation (no curve relation used). -/
theorem crossR_bp_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w6 w6 w6 w6 1 1 0 0 1 0 0 0,
    Rv_2_6 h h0 h1, Rv_22_6 h h0 h1]
  ring
/-- Residual `crossC_bp_tp1`: ordered pairing of block column `bp` against `tp1`.
entry-level cancellation (no curve relation used). -/
theorem crossR_bp_tp1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
      (quad012 w12 w12 w12 w12 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w2 w22 w2 w22 w12 w12 w12 w12 1 1 0 0 1 0 0 0,
    Rv_2_12 h h0 h1, Rv_22_12 h h0 h1]
  ring
/-- Residual `crossC_de_bp`: ordered pairing of block column `de` against `bp`.
curve cancellation: the four raw entries sum to -2Y - 2Z. -/
theorem crossR_de_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w2 w22 w2 w22 1 (-1) 0 0 1 1 0 0,
    Rv_16_2 h h0 h1, Rv_16_22 h h0 h1, Rv_20_2 h h0 h1, Rv_20_22 h h0 h1]
  linear_combination (-2 : ℝ) * Ycurve h h0 h1 + (-2 : ℝ) * Zcurve h h0 h1
/-- Residual `crossC_de_tp0`: ordered pairing of block column `de` against `tp0`.
entry-level cancellation (no curve relation used). -/
theorem crossR_de_tp0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
      (quad012 w6 w6 w6 w6 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w6 w6 w6 w6 1 (-1) 0 0 1 0 0 0,
    Rv_16_6 h h0 h1, Rv_20_6 h h0 h1]
  ring
/-- Residual `crossC_ga_am`: ordered pairing of block column `ga` against `am`.
curve cancellation: the four raw entries sum to 2Y + 2Z. -/
theorem crossR_ga_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w1 w23 w1 w23 1 1 0 0 1 (-1) 0 0,
    Rv_17_1 h h0 h1, Rv_17_23 h h0 h1, Rv_19_1 h h0 h1, Rv_19_23 h h0 h1]
  linear_combination (2 : ℝ) * Ycurve h h0 h1 + (2 : ℝ) * Zcurve h h0 h1
/-- Residual `crossC_ga_t0`: ordered pairing of block column `ga` against `t0`.
entry-level cancellation (no curve relation used). -/
theorem crossR_ga_t0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
      (quad012 w3 w3 w3 w3 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w3 w3 w3 w3 1 1 0 0 1 0 0 0,
    Rv_17_3 h h0 h1, Rv_19_3 h h0 h1]
  ring
/-- Residual `crossC_s0_u1`: ordered pairing of block column `s0` against `u1`.
entry-level cancellation (no curve relation used). -/
theorem crossR_s0_u1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w4 w8 w4 w8 1 0 0 0 1 (-1) 0 0,
    Rv_0_4 h h0 h1, Rv_0_8 h h0 h1]
  ring
/-- Residual `crossC_s0_v1`: ordered pairing of block column `s0` against `v1`.
entry-level cancellation (no curve relation used). -/
theorem crossR_s0_v1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
      (quad012 w10 w14 w10 w14 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w0 w0 w0 w0 w10 w14 w10 w14 1 0 0 0 1 1 0 0,
    Rv_0_10 h h0 h1, Rv_0_14 h h0 h1]
  ring
/-- Residual `crossC_s21_u2`: ordered pairing of block column `s21` against `u2`.
entry-level cancellation (no curve relation used). -/
theorem crossR_s21_u2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
      (quad012 w5 w7 w5 w7 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w21 w21 w21 w21 w5 w7 w5 w7 1 0 0 0 1 1 0 0,
    Rv_21_5 h h0 h1, Rv_21_7 h h0 h1]
  ring
/-- Residual `crossC_t0_ga`: ordered pairing of block column `t0` against `ga`.
entry-level cancellation (no curve relation used). -/
theorem crossR_t0_ga (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
      (quad012 w17 w19 w17 w19 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w3 w3 w3 w3 w17 w19 w17 w19 1 0 0 0 1 1 0 0,
    Rv_3_17 h h0 h1, Rv_3_19 h h0 h1]
  ring
/-- Residual `crossC_t1_am`: ordered pairing of block column `t1` against `am`.
entry-level cancellation (no curve relation used). -/
theorem crossR_t1_am (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
      (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w9 w9 w9 w9 w1 w23 w1 w23 1 0 0 0 1 (-1) 0 0,
    Rv_9_1 h h0 h1, Rv_9_23 h h0 h1]
  ring
/-- Residual `crossC_t2_ap`: ordered pairing of block column `t2` against `ap`.
curve cancellation: the four raw entries sum to 2Y - 2Z. -/
theorem crossR_t2_ap (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
      (quad012 w1 w23 w1 w23 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w17 w19 w17 w19 w1 w23 w1 w23 1 (-1) 0 0 1 1 0 0,
    Rv_17_1 h h0 h1, Rv_17_23 h h0 h1, Rv_19_1 h h0 h1, Rv_19_23 h h0 h1]
  linear_combination (2 : ℝ) * Ycurve h h0 h1 + (-2 : ℝ) * Zcurve h h0 h1
/-- Residual `crossC_tp0_bp`: ordered pairing of block column `tp0` against `bp`.
entry-level cancellation (no curve relation used). -/
theorem crossR_tp0_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w2 w22 w2 w22 1 0 0 0 1 1 0 0,
    Rv_6_2 h h0 h1, Rv_6_22 h h0 h1]
  ring
/-- Residual `crossC_tp0_de`: ordered pairing of block column `tp0` against `de`.
entry-level cancellation (no curve relation used). -/
theorem crossR_tp0_de (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
      (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w6 w6 w6 w6 w16 w20 w16 w20 1 0 0 0 1 (-1) 0 0,
    Rv_6_16 h h0 h1, Rv_6_20 h h0 h1]
  ring
/-- Residual `crossC_tp1_bp`: ordered pairing of block column `tp1` against `bp`.
entry-level cancellation (no curve relation used). -/
theorem crossR_tp1_bp (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
      (quad012 w2 w22 w2 w22 1 1 0 0) = 0 := by
  rw [B012_quad_cross h w12 w12 w12 w12 w2 w22 w2 w22 1 0 0 0 1 1 0 0,
    Rv_12_2 h h0 h1, Rv_12_22 h h0 h1]
  ring
/-- Residual `crossC_tp2_bm`: ordered pairing of block column `tp2` against `bm`.
curve cancellation: the four raw entries sum to -2Y + 2Z. -/
theorem crossR_tp2_bm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
      (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0 := by
  rw [B012_quad_cross h w16 w20 w16 w20 w2 w22 w2 w22 1 1 0 0 1 (-1) 0 0,
    Rv_16_2 h h0 h1, Rv_16_22 h h0 h1, Rv_20_2 h h0 h1, Rv_20_22 h h0 h1]
  linear_combination (-2 : ℝ) * Ycurve h h0 h1 + (2 : ℝ) * Zcurve h h0 h1
/-- Residual `crossC_u1_a0`: ordered pairing of block column `u1` against `a0`.
entry-level cancellation (no curve relation used). -/
theorem crossR_u1_a0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w18 w18 w18 w18 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w18 w18 w18 w18 1 (-1) 0 0 1 0 0 0,
    Rv_4_18 h h0 h1, Rv_8_18 h h0 h1]
  ring
/-- Residual `crossC_u1_s0`: ordered pairing of block column `u1` against `s0`.
entry-level cancellation (no curve relation used). -/
theorem crossR_u1_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w4 w8 w4 w8 w0 w0 w0 w0 1 (-1) 0 0 1 0 0 0,
    Rv_4_0 h h0 h1, Rv_8_0 h h0 h1]
  ring
/-- Residual `crossC_u2_b0`: ordered pairing of block column `u2` against `b0`.
entry-level cancellation (no curve relation used). -/
theorem crossR_u2_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w15 w15 w15 w15 1 1 0 0 (-1) 0 0 0,
    Rv_5_15 h h0 h1, Rv_7_15 h h0 h1]
  ring
/-- Residual `crossC_u2_s21`: ordered pairing of block column `u2` against `s21`.
entry-level cancellation (no curve relation used). -/
theorem crossR_u2_s21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
      (quad012 w21 w21 w21 w21 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w5 w7 w5 w7 w21 w21 w21 w21 1 1 0 0 1 0 0 0,
    Rv_5_21 h h0 h1, Rv_7_21 h h0 h1]
  ring
/-- Residual `crossC_v1_s0`: ordered pairing of block column `v1` against `s0`.
entry-level cancellation (no curve relation used). -/
theorem crossR_v1_s0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
      (quad012 w0 w0 w0 w0 1 0 0 0) = 0 := by
  rw [B012_quad_cross h w10 w14 w10 w14 w0 w0 w0 w0 1 1 0 0 1 0 0 0,
    Rv_10_0 h h0 h1, Rv_14_0 h h0 h1]
  ring
/-- Residual `crossC_v2_b0`: ordered pairing of block column `v2` against `b0`.
entry-level cancellation (no curve relation used). -/
theorem crossR_v2_b0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
      (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 := by
  rw [B012_quad_cross h w11 w13 w11 w13 w15 w15 w15 w15 1 (-1) 0 0 (-1) 0 0 0,
    Rv_11_15 h h0 h1, Rv_13_15 h h0 h1]
  ring

/-! ## 2.  The thirty-two as one conjunction -/

/-- **Clause X residual.**  All thirty-two ordered cross-block pairings that
review016 `coverage.json` left open, on the actual domain `0 < h < 1`. -/
theorem crossResidual020 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
          (quad012 w0 w0 w0 w0 1 0 0 0) = 0
      ∧ B012 h (quad012 w18 w18 w18 w18 1 0 0 0)
          (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0
      ∧ B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
          (quad012 w17 w19 w17 w19 1 1 0 0) = 0
      ∧ B012 h (quad012 w1 w23 w1 w23 1 (-1) 0 0)
          (quad012 w9 w9 w9 w9 1 0 0 0) = 0
      ∧ B012 h (quad012 w1 w23 w1 w23 1 1 0 0)
          (quad012 w17 w19 w17 w19 1 (-1) 0 0) = 0
      ∧ B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
          (quad012 w21 w21 w21 w21 1 0 0 0) = 0
      ∧ B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
          (quad012 w5 w7 w5 w7 1 1 0 0) = 0
      ∧ B012 h (quad012 w15 w15 w15 w15 (-1) 0 0 0)
          (quad012 w11 w13 w11 w13 1 (-1) 0 0) = 0
      ∧ B012 h (quad012 w2 w22 w2 w22 1 (-1) 0 0)
          (quad012 w16 w20 w16 w20 1 1 0 0) = 0
      ∧ B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
          (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0
      ∧ B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
          (quad012 w6 w6 w6 w6 1 0 0 0) = 0
      ∧ B012 h (quad012 w2 w22 w2 w22 1 1 0 0)
          (quad012 w12 w12 w12 w12 1 0 0 0) = 0
      ∧ B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
          (quad012 w2 w22 w2 w22 1 1 0 0) = 0
      ∧ B012 h (quad012 w16 w20 w16 w20 1 (-1) 0 0)
          (quad012 w6 w6 w6 w6 1 0 0 0) = 0
      ∧ B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
          (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0
      ∧ B012 h (quad012 w17 w19 w17 w19 1 1 0 0)
          (quad012 w3 w3 w3 w3 1 0 0 0) = 0
      ∧ B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
          (quad012 w4 w8 w4 w8 1 (-1) 0 0) = 0
      ∧ B012 h (quad012 w0 w0 w0 w0 1 0 0 0)
          (quad012 w10 w14 w10 w14 1 1 0 0) = 0
      ∧ B012 h (quad012 w21 w21 w21 w21 1 0 0 0)
          (quad012 w5 w7 w5 w7 1 1 0 0) = 0
      ∧ B012 h (quad012 w3 w3 w3 w3 1 0 0 0)
          (quad012 w17 w19 w17 w19 1 1 0 0) = 0
      ∧ B012 h (quad012 w9 w9 w9 w9 1 0 0 0)
          (quad012 w1 w23 w1 w23 1 (-1) 0 0) = 0
      ∧ B012 h (quad012 w17 w19 w17 w19 1 (-1) 0 0)
          (quad012 w1 w23 w1 w23 1 1 0 0) = 0
      ∧ B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
          (quad012 w2 w22 w2 w22 1 1 0 0) = 0
      ∧ B012 h (quad012 w6 w6 w6 w6 1 0 0 0)
          (quad012 w16 w20 w16 w20 1 (-1) 0 0) = 0
      ∧ B012 h (quad012 w12 w12 w12 w12 1 0 0 0)
          (quad012 w2 w22 w2 w22 1 1 0 0) = 0
      ∧ B012 h (quad012 w16 w20 w16 w20 1 1 0 0)
          (quad012 w2 w22 w2 w22 1 (-1) 0 0) = 0
      ∧ B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
          (quad012 w18 w18 w18 w18 1 0 0 0) = 0
      ∧ B012 h (quad012 w4 w8 w4 w8 1 (-1) 0 0)
          (quad012 w0 w0 w0 w0 1 0 0 0) = 0
      ∧ B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
          (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0
      ∧ B012 h (quad012 w5 w7 w5 w7 1 1 0 0)
          (quad012 w21 w21 w21 w21 1 0 0 0) = 0
      ∧ B012 h (quad012 w10 w14 w10 w14 1 1 0 0)
          (quad012 w0 w0 w0 w0 1 0 0 0) = 0
      ∧ B012 h (quad012 w11 w13 w11 w13 1 (-1) 0 0)
          (quad012 w15 w15 w15 w15 (-1) 0 0 0) = 0 :=
  ⟨crossR_a0_s0 h h0 h1,
   crossR_a0_u1 h h0 h1,
   crossR_am_ga h h0 h1,
   crossR_am_t1 h h0 h1,
   crossR_ap_t2 h h0 h1,
   crossR_b0_s21 h h0 h1,
   crossR_b0_u2 h h0 h1,
   crossR_b0_v2 h h0 h1,
   crossR_bm_tp2 h h0 h1,
   crossR_bp_de h h0 h1,
   crossR_bp_tp0 h h0 h1,
   crossR_bp_tp1 h h0 h1,
   crossR_de_bp h h0 h1,
   crossR_de_tp0 h h0 h1,
   crossR_ga_am h h0 h1,
   crossR_ga_t0 h h0 h1,
   crossR_s0_u1 h h0 h1,
   crossR_s0_v1 h h0 h1,
   crossR_s21_u2 h h0 h1,
   crossR_t0_ga h h0 h1,
   crossR_t1_am h h0 h1,
   crossR_t2_ap h h0 h1,
   crossR_tp0_bp h h0 h1,
   crossR_tp0_de h h0 h1,
   crossR_tp1_bp h h0 h1,
   crossR_tp2_bm h h0 h1,
   crossR_u1_a0 h h0 h1,
   crossR_u1_s0 h h0 h1,
   crossR_u2_b0 h h0 h1,
   crossR_u2_s21 h h0 h1,
   crossR_v1_s0 h h0 h1,
   crossR_v2_b0 h h0 h1⟩

end KWCrossResidual020
