/-
Job `zero-raw-quadratic-assembly-026`, target `Z0-DEC-QA-Lean`.  `Bridge026`: the literal
colOf/selector bridge.  (1) index identities `w_n = ii_n` (all `rfl`), (2) the 24 alias lemmas
`colOf k = <accepted supplier column>` (cA*, cB*, colT, colTp, the literal pair/scalar quad012
columns), (3) the 24 selector arms `selOf k z = sel_* z` (all `rfl`), (4) the Finset-form
reconstruction `z = fun i => ∑ k, selOf k z * colOf k i` from the accepted `recon_eq`, and
(5) the FIRST-GATE evaluated doubled-column restriction `Q012 h (y • colOf 1) = y*y*M11`.
No symmetry, shift, sign or positivity is assumed anywhere.
-/
import BasisBridge025

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWRawQuadratic026

open KWZeroRaw012 KWPhysK2096 KWBasis016 KWCrossZero016 KWCrossComplete020 KWBasisBridge025
open KWRawRestrictions020 KWFamilyIB021 KWZeroFamilyII013 KWRestrictionsConsumer024

/-! ## 1. Index identities -/
theorem w0_ii0 : w0 = ii0 := rfl
theorem w1_ii1 : w1 = ii1 := rfl
theorem w2_ii2 : w2 = ii2 := rfl
theorem w4_ii4 : w4 = ii4 := rfl
theorem w5_ii5 : w5 = ii5 := rfl
theorem w7_ii7 : w7 = ii7 := rfl
theorem w8_ii8 : w8 = ii8 := rfl
theorem w10_ii10 : w10 = ii10 := rfl
theorem w11_ii11 : w11 = ii11 := rfl
theorem w13_ii13 : w13 = ii13 := rfl
theorem w14_ii14 : w14 = ii14 := rfl
theorem w16_ii16 : w16 = ii16 := rfl
theorem w17_ii17 : w17 = ii17 := rfl
theorem w19_ii19 : w19 = ii19 := rfl
theorem w20_ii20 : w20 = ii20 := rfl
theorem w21_ii21 : w21 = ii21 := rfl
theorem w22_ii22 : w22 = ii22 := rfl
theorem w23_ii23 : w23 = ii23 := rfl
theorem w0_n : w0 = (0 : Fin 24) := rfl
theorem w1_n : w1 = (1 : Fin 24) := rfl
theorem w2_n : w2 = (2 : Fin 24) := rfl
theorem w3_n : w3 = (3 : Fin 24) := rfl
theorem w4_n : w4 = (4 : Fin 24) := rfl
theorem w5_n : w5 = (5 : Fin 24) := rfl
theorem w6_n : w6 = (6 : Fin 24) := rfl
theorem w7_n : w7 = (7 : Fin 24) := rfl
theorem w8_n : w8 = (8 : Fin 24) := rfl
theorem w9_n : w9 = (9 : Fin 24) := rfl
theorem w10_n : w10 = (10 : Fin 24) := rfl
theorem w11_n : w11 = (11 : Fin 24) := rfl
theorem w12_n : w12 = (12 : Fin 24) := rfl
theorem w13_n : w13 = (13 : Fin 24) := rfl
theorem w14_n : w14 = (14 : Fin 24) := rfl
theorem w15_n : w15 = (15 : Fin 24) := rfl
theorem w16_n : w16 = (16 : Fin 24) := rfl
theorem w17_n : w17 = (17 : Fin 24) := rfl
theorem w18_n : w18 = (18 : Fin 24) := rfl
theorem w19_n : w19 = (19 : Fin 24) := rfl
theorem w20_n : w20 = (20 : Fin 24) := rfl
theorem w21_n : w21 = (21 : Fin 24) := rfl
theorem w22_n : w22 = (22 : Fin 24) := rfl
theorem w23_n : w23 = (23 : Fin 24) := rfl

theorem ii0_n : ii0 = (0 : Fin 24) := rfl
theorem ii1_n : ii1 = (1 : Fin 24) := rfl
theorem ii2_n : ii2 = (2 : Fin 24) := rfl
theorem ii4_n : ii4 = (4 : Fin 24) := rfl
theorem ii5_n : ii5 = (5 : Fin 24) := rfl
theorem ii7_n : ii7 = (7 : Fin 24) := rfl
theorem ii8_n : ii8 = (8 : Fin 24) := rfl
theorem ii10_n : ii10 = (10 : Fin 24) := rfl
theorem ii11_n : ii11 = (11 : Fin 24) := rfl
theorem ii13_n : ii13 = (13 : Fin 24) := rfl
theorem ii14_n : ii14 = (14 : Fin 24) := rfl
theorem ii16_n : ii16 = (16 : Fin 24) := rfl
theorem ii17_n : ii17 = (17 : Fin 24) := rfl
theorem ii19_n : ii19 = (19 : Fin 24) := rfl
theorem ii20_n : ii20 = (20 : Fin 24) := rfl
theorem ii21_n : ii21 = (21 : Fin 24) := rfl
theorem ii22_n : ii22 = (22 : Fin 24) := rfl
theorem ii23_n : ii23 = (23 : Fin 24) := rfl
theorem jj18_n : jj18 = (18 : Fin 24) := rfl
theorem jj15_n : jj15 = (15 : Fin 24) := rfl

/-! ## 2. The 24 colOf arms (rfl) and alias lemmas -/
theorem colOf_arm_0 : colOf 0 = quad012 w18 w18 w18 w18 1 0 0 0 := rfl
theorem colOf_arm_1 : colOf 1 = quad012 w4 w8 w4 w8 1 1 0 0 := rfl
theorem colOf_arm_2 : colOf 2 = quad012 w10 w14 w10 w14 (-1) 1 0 0 := rfl
theorem colOf_arm_3 : colOf 3 = quad012 w15 w15 w15 w15 (-1) 0 0 0 := rfl
theorem colOf_arm_4 : colOf 4 = quad012 w5 w7 w5 w7 1 (-1) 0 0 := rfl
theorem colOf_arm_5 : colOf 5 = quad012 w11 w13 w11 w13 (-1) (-1) 0 0 := rfl
theorem colOf_arm_6 : colOf 6 = quad012 w3 w3 w3 w3 1 0 0 0 := rfl
theorem colOf_arm_7 : colOf 7 = quad012 w9 w9 w9 w9 1 0 0 0 := rfl
theorem colOf_arm_8 : colOf 8 = quad012 w17 w19 w17 w19 1 (-1) 0 0 := rfl
theorem colOf_arm_9 : colOf 9 = quad012 w6 w6 w6 w6 1 0 0 0 := rfl
theorem colOf_arm_10 : colOf 10 = quad012 w12 w12 w12 w12 1 0 0 0 := rfl
theorem colOf_arm_11 : colOf 11 = quad012 w16 w20 w16 w20 1 1 0 0 := rfl
theorem colOf_arm_12 : colOf 12 = quad012 w4 w8 w4 w8 1 (-1) 0 0 := rfl
theorem colOf_arm_13 : colOf 13 = quad012 w10 w14 w10 w14 1 1 0 0 := rfl
theorem colOf_arm_14 : colOf 14 = quad012 w5 w7 w5 w7 1 1 0 0 := rfl
theorem colOf_arm_15 : colOf 15 = quad012 w11 w13 w11 w13 1 (-1) 0 0 := rfl
theorem colOf_arm_16 : colOf 16 = quad012 w0 w0 w0 w0 1 0 0 0 := rfl
theorem colOf_arm_17 : colOf 17 = quad012 w21 w21 w21 w21 1 0 0 0 := rfl
theorem colOf_arm_18 : colOf 18 = quad012 w1 w23 w1 w23 1 1 0 0 := rfl
theorem colOf_arm_19 : colOf 19 = quad012 w1 w23 w1 w23 1 (-1) 0 0 := rfl
theorem colOf_arm_20 : colOf 20 = quad012 w2 w22 w2 w22 1 1 0 0 := rfl
theorem colOf_arm_21 : colOf 21 = quad012 w2 w22 w2 w22 1 (-1) 0 0 := rfl
theorem colOf_arm_22 : colOf 22 = quad012 w17 w19 w17 w19 1 1 0 0 := rfl
theorem colOf_arm_23 : colOf 23 = quad012 w16 w20 w16 w20 1 (-1) 0 0 := rfl
theorem colOf_0 : colOf 0 = cA0 := rfl
theorem colOf_1 : colOf 1 = cA1 := by
  rw [colOf_arm_1]; funext i; simp only [quad012, cA1, w4_ii4, w8_ii8]; ring
theorem colOf_2 : colOf 2 = cA2 := by
  rw [colOf_arm_2]; funext i; simp only [quad012, cA2, w10_ii10, w14_ii14]; ring
theorem colOf_3 : colOf 3 = cB0 := rfl
theorem colOf_4 : colOf 4 = cB1 := by
  rw [colOf_arm_4]; funext i; simp only [quad012, cB1, w5_ii5, w7_ii7]; ring
theorem colOf_5 : colOf 5 = cB2 := by
  rw [colOf_arm_5]; funext i; simp only [quad012, cB2, w11_ii11, w13_ii13]; ring
theorem colOf_6 : colOf 6 = colT 0 := by
  have t : colT 0 = (fun i => if i = 3 then (1:ℝ) else 0) := rfl
  rw [colOf_arm_6, t]; funext i; simp only [quad012, e012, w3_n]; ring
theorem colOf_7 : colOf 7 = colT 1 := by
  have t : colT 1 = (fun i => if i = 9 then (1:ℝ) else 0) := rfl
  rw [colOf_arm_7, t]; funext i; simp only [quad012, e012, w9_n]; ring
theorem colOf_8 : colOf 8 = colT 2 := by
  have t : colT 2 = (fun i => (if i = 17 then (1:ℝ) else 0) - (if i = 19 then (1:ℝ) else 0)) := rfl
  rw [colOf_arm_8, t]; funext i; simp only [quad012, e012, w17_n, w19_n]; ring
theorem colOf_9 : colOf 9 = colTp 0 := by
  have t : colTp 0 = (fun i => if i = 6 then (1:ℝ) else 0) := rfl
  rw [colOf_arm_9, t]; funext i; simp only [quad012, e012, w6_n]; ring
theorem colOf_10 : colOf 10 = colTp 1 := by
  have t : colTp 1 = (fun i => if i = 12 then (1:ℝ) else 0) := rfl
  rw [colOf_arm_10, t]; funext i; simp only [quad012, e012, w12_n]; ring
theorem colOf_11 : colOf 11 = colTp 2 := by
  have t : colTp 2 = (fun i => (if i = 16 then (1:ℝ) else 0) + (if i = 20 then (1:ℝ) else 0)) := rfl
  rw [colOf_arm_11, t]; funext i; simp only [quad012, e012, w16_n, w20_n]; ring
theorem colOf_12 : colOf 12 = quad012 ii4 ii8 ii10 ii14 1 (-1) 0 0 := by
  rw [colOf_arm_12]; funext i; simp only [quad012, w4_ii4, w8_ii8]; ring
theorem colOf_13 : colOf 13 = quad012 ii4 ii8 ii10 ii14 0 0 1 1 := by
  rw [colOf_arm_13]; funext i; simp only [quad012, w10_ii10, w14_ii14]; ring
theorem colOf_14 : colOf 14 = quad012 ii5 ii7 ii11 ii13 1 1 0 0 := by
  rw [colOf_arm_14]; funext i; simp only [quad012, w5_ii5, w7_ii7]; ring
theorem colOf_15 : colOf 15 = quad012 ii5 ii7 ii11 ii13 0 0 1 (-1) := by
  rw [colOf_arm_15]; funext i; simp only [quad012, w11_ii11, w13_ii13]; ring
theorem colOf_16 : colOf 16 = quad012 ii0 ii0 ii0 ii0 1 0 0 0 := rfl
theorem colOf_17 : colOf 17 = quad012 ii21 ii21 ii21 ii21 1 0 0 0 := rfl
theorem colOf_18 : colOf 18 = quad012 ii1 ii23 ii1 ii23 1 1 0 0 := rfl
theorem colOf_19 : colOf 19 = quad012 ii1 ii23 ii1 ii23 1 (-1) 0 0 := rfl
theorem colOf_20 : colOf 20 = quad012 ii2 ii22 ii2 ii22 1 1 0 0 := rfl
theorem colOf_21 : colOf 21 = quad012 ii2 ii22 ii2 ii22 1 (-1) 0 0 := rfl
theorem colOf_22 : colOf 22 = quad012 ii17 ii19 ii17 ii19 1 1 0 0 := rfl
theorem colOf_23 : colOf 23 = quad012 ii16 ii20 ii16 ii20 1 (-1) 0 0 := rfl

/-! ## 3. Selector arms -/
theorem selOf_0 (z : Fin 24 → ℝ) : selOf 0 z = sel_a0 z := rfl
theorem selOf_1 (z : Fin 24 → ℝ) : selOf 1 z = sel_a1 z := rfl
theorem selOf_2 (z : Fin 24 → ℝ) : selOf 2 z = sel_a2 z := rfl
theorem selOf_3 (z : Fin 24 → ℝ) : selOf 3 z = sel_b0 z := rfl
theorem selOf_4 (z : Fin 24 → ℝ) : selOf 4 z = sel_b1 z := rfl
theorem selOf_5 (z : Fin 24 → ℝ) : selOf 5 z = sel_b2 z := rfl
theorem selOf_6 (z : Fin 24 → ℝ) : selOf 6 z = sel_t0 z := rfl
theorem selOf_7 (z : Fin 24 → ℝ) : selOf 7 z = sel_t1 z := rfl
theorem selOf_8 (z : Fin 24 → ℝ) : selOf 8 z = sel_t2 z := rfl
theorem selOf_9 (z : Fin 24 → ℝ) : selOf 9 z = sel_tp0 z := rfl
theorem selOf_10 (z : Fin 24 → ℝ) : selOf 10 z = sel_tp1 z := rfl
theorem selOf_11 (z : Fin 24 → ℝ) : selOf 11 z = sel_tp2 z := rfl
theorem selOf_12 (z : Fin 24 → ℝ) : selOf 12 z = sel_u1 z := rfl
theorem selOf_13 (z : Fin 24 → ℝ) : selOf 13 z = sel_v1 z := rfl
theorem selOf_14 (z : Fin 24 → ℝ) : selOf 14 z = sel_u2 z := rfl
theorem selOf_15 (z : Fin 24 → ℝ) : selOf 15 z = sel_v2 z := rfl
theorem selOf_16 (z : Fin 24 → ℝ) : selOf 16 z = sel_s0 z := rfl
theorem selOf_17 (z : Fin 24 → ℝ) : selOf 17 z = sel_s21 z := rfl
theorem selOf_18 (z : Fin 24 → ℝ) : selOf 18 z = sel_ap z := rfl
theorem selOf_19 (z : Fin 24 → ℝ) : selOf 19 z = sel_am z := rfl
theorem selOf_20 (z : Fin 24 → ℝ) : selOf 20 z = sel_bp z := rfl
theorem selOf_21 (z : Fin 24 → ℝ) : selOf 21 z = sel_bm z := rfl
theorem selOf_22 (z : Fin 24 → ℝ) : selOf 22 z = sel_ga z := rfl
theorem selOf_23 (z : Fin 24 → ℝ) : selOf 23 z = sel_de z := rfl

/-! ## 4. colOf against the accepted KWBasis016 columns, and the Finset reconstruction -/
theorem colOf_col016_0 : colOf 0 = col_a0 := by
  rw [colOf_arm_0]; funext i; simp only [quad012, col_a0, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_1 : colOf 1 = col_a1 := by
  rw [colOf_arm_1]; funext i; simp only [quad012, col_a1, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_2 : colOf 2 = col_a2 := by
  rw [colOf_arm_2]; funext i; simp only [quad012, col_a2, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_3 : colOf 3 = col_b0 := by
  rw [colOf_arm_3]; funext i; simp only [quad012, col_b0, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_4 : colOf 4 = col_b1 := by
  rw [colOf_arm_4]; funext i; simp only [quad012, col_b1, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_5 : colOf 5 = col_b2 := by
  rw [colOf_arm_5]; funext i; simp only [quad012, col_b2, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_6 : colOf 6 = col_t0 := by
  rw [colOf_arm_6]; funext i; simp only [quad012, col_t0, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_7 : colOf 7 = col_t1 := by
  rw [colOf_arm_7]; funext i; simp only [quad012, col_t1, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_8 : colOf 8 = col_t2 := by
  rw [colOf_arm_8]; funext i; simp only [quad012, col_t2, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_9 : colOf 9 = col_tp0 := by
  rw [colOf_arm_9]; funext i; simp only [quad012, col_tp0, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_10 : colOf 10 = col_tp1 := by
  rw [colOf_arm_10]; funext i; simp only [quad012, col_tp1, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_11 : colOf 11 = col_tp2 := by
  rw [colOf_arm_11]; funext i; simp only [quad012, col_tp2, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_12 : colOf 12 = col_u1 := by
  rw [colOf_arm_12]; funext i; simp only [quad012, col_u1, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_13 : colOf 13 = col_v1 := by
  rw [colOf_arm_13]; funext i; simp only [quad012, col_v1, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_14 : colOf 14 = col_u2 := by
  rw [colOf_arm_14]; funext i; simp only [quad012, col_u2, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_15 : colOf 15 = col_v2 := by
  rw [colOf_arm_15]; funext i; simp only [quad012, col_v2, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_16 : colOf 16 = col_s0 := by
  rw [colOf_arm_16]; funext i; simp only [quad012, col_s0, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_17 : colOf 17 = col_s21 := by
  rw [colOf_arm_17]; funext i; simp only [quad012, col_s21, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_18 : colOf 18 = col_ap := by
  rw [colOf_arm_18]; funext i; simp only [quad012, col_ap, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_19 : colOf 19 = col_am := by
  rw [colOf_arm_19]; funext i; simp only [quad012, col_am, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_20 : colOf 20 = col_bp := by
  rw [colOf_arm_20]; funext i; simp only [quad012, col_bp, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_21 : colOf 21 = col_bm := by
  rw [colOf_arm_21]; funext i; simp only [quad012, col_bm, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_22 : colOf 22 = col_ga := by
  rw [colOf_arm_22]; funext i; simp only [quad012, col_ga, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring
theorem colOf_col016_23 : colOf 23 = col_de := by
  rw [colOf_arm_23]; funext i; simp only [quad012, col_de, w0_n, w1_n, w2_n, w3_n, w4_n, w5_n, w6_n, w7_n, w8_n, w9_n, w10_n, w11_n, w12_n, w13_n, w14_n, w15_n, w16_n, w17_n, w18_n, w19_n, w20_n, w21_n, w22_n, w23_n]; ring

/-- The accepted `recon` in Finset/colOf form (the bridge review025 asked for). -/
theorem recon_colOf026 (z : Fin 24 → ℝ) : recon z = fun i => ∑ k : Fin 24, selOf k z * colOf k i := by
  funext i
  rw [expand24]
  simp only [recon, selOf_0, selOf_1, selOf_2, selOf_3, selOf_4, selOf_5, selOf_6, selOf_7, selOf_8, selOf_9, selOf_10, selOf_11, selOf_12, selOf_13, selOf_14, selOf_15, selOf_16, selOf_17, selOf_18, selOf_19, selOf_20, selOf_21, selOf_22, selOf_23, colOf_col016_0, colOf_col016_1, colOf_col016_2, colOf_col016_3, colOf_col016_4, colOf_col016_5, colOf_col016_6, colOf_col016_7, colOf_col016_8, colOf_col016_9, colOf_col016_10, colOf_col016_11, colOf_col016_12, colOf_col016_13, colOf_col016_14, colOf_col016_15, colOf_col016_16, colOf_col016_17, colOf_col016_18, colOf_col016_19, colOf_col016_20, colOf_col016_21, colOf_col016_22, colOf_col016_23]

/-- **Clause R in Finset/colOf form**: every `z : Fin 24 → ℝ` is `∑ k, selOf k z • colOf k`. -/
theorem reconstruction026 (z : Fin 24 → ℝ) : z = fun i => ∑ k : Fin 24, selOf k z * colOf k i :=
  (recon_eq z).symm.trans (recon_colOf026 z)

/-! ## 5. FIRST GATE: the evaluated doubled column `e4 + e8` (colOf 1 = cA1) -/
theorem ent_1_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 1) (colOf 1) = (4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2 := by
  rw [colOf_1]; exact (restrictions_and_normalization024 h h0 h1).1.1.2.2.2.1

theorem doubled_column_evaluated026 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : ℝ) :
    Q012 h (fun i => y * colOf 1 i) = (y * y) * ((4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2) := by
  unfold Q012; rw [B012_smul_left, B012_smul_right, ent_1_1 h h0 h1]; ring

end KWRawQuadratic026
