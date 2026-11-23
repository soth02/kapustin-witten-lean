/-
Job `zero-raw-quadratic-assembly-026`, target `Z0-DEC-QA-Lean`.  `RawQuadratic026`: the
UNIVERSAL literal raw quadratic identity.  All 52 same-block entries `B012 h (colOf k) (colOf l)`
are EVALUATED from the accepted `restrictions_and_normalization024` (through the Bridge026 aliases);
all 524 ordered cross-block pairings vanish by the accepted `cross_complete020`; the expansion is
the accepted generic bilinearity of `BasisBridge025` applied to the Finset reconstruction.
The exported `raw_quadratic026` quantifies an ARBITRARY `z : Fin 24 → ℝ` and `0 < h < 1`, and its
right-hand side is STATEMENT014 §6 with every M, N, N', P, e, f, g, 8 coefficient literal.
No symmetry of R096, no shift R + 2G, no sign, no positivity, no profile, no differentiation.
-/
import Bridge026

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWRawQuadratic026

open KWZeroRaw012 KWPhysK2096 KWBasis016 KWCrossZero016 KWCrossComplete020 KWBasisBridge025
open KWRawRestrictions020 KWFamilyIB021 KWZeroFamilyII013 KWRestrictionsConsumer024

/-! ## 1. The eight scalar restrictions at y = 1 -/
theorem scalars026 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 ii0 ii0 ii0 ii0 1 0 0 0) (quad012 ii0 ii0 ii0 ii0 1 0 0 0) = (2 - 3*h^2 + 2*h^4) / (h^2 * (1 - h^2))
    ∧ B012 h (quad012 ii21 ii21 ii21 ii21 1 0 0 0) (quad012 ii21 ii21 ii21 ii21 1 0 0 0) = (2 - 3*h^2 + 2*h^4) / (h^2 * (1 - h^2))
    ∧ B012 h (quad012 ii1 ii23 ii1 ii23 1 1 0 0) (quad012 ii1 ii23 ii1 ii23 1 1 0 0) = (4 - 2*h^2) / (h^2 * (1 - h^2))
    ∧ B012 h (quad012 ii1 ii23 ii1 ii23 1 (-1) 0 0) (quad012 ii1 ii23 ii1 ii23 1 (-1) 0 0) = (4 + 6*h^2 - 8*h^4) / (h^2 * (1 - h^2))
    ∧ B012 h (quad012 ii2 ii22 ii2 ii22 1 1 0 0) (quad012 ii2 ii22 ii2 ii22 1 1 0 0) = (4 + 6*h^2 - 8*h^4) / (h^2 * (1 - h^2))
    ∧ B012 h (quad012 ii2 ii22 ii2 ii22 1 (-1) 0 0) (quad012 ii2 ii22 ii2 ii22 1 (-1) 0 0) = (4 - 2*h^2) / (h^2 * (1 - h^2))
    ∧ B012 h (quad012 ii17 ii19 ii17 ii19 1 1 0 0) (quad012 ii17 ii19 ii17 ii19 1 1 0 0) = 8
    ∧ B012 h (quad012 ii16 ii20 ii16 ii20 1 (-1) 0 0) (quad012 ii16 ii20 ii16 ii20 1 (-1) 0 0) = 8 := by
  simpa only [one_mul, mul_one, Q012] using (restrictions_and_normalization024 h h0 h1).1.2.2.2.2 1

/-! ## 2. All 52 evaluated same-block entries -/
theorem ent_0_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 0) (colOf 0) = 2 * (1 - h ^ 2) / h ^ 2 := by
  rw [colOf_0]; exact (restrictions_and_normalization024 h h0 h1).1.1.1
theorem ent_0_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 0) (colOf 1) = -4 * h := by
  rw [colOf_0, colOf_1]; exact (restrictions_and_normalization024 h h0 h1).1.1.2.1
theorem ent_0_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 0) (colOf 2) = -4 * sq096 h * (1 + h ^ 2) / h ^ 2 := by
  rw [colOf_0, colOf_2]; exact (restrictions_and_normalization024 h h0 h1).1.1.2.2.2.2.1
theorem ent_1_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 1) (colOf 0) = -4 * h := by
  rw [colOf_1, colOf_0]; exact (restrictions_and_normalization024 h h0 h1).1.1.2.2.1
theorem ent_1_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 1) (colOf 2) = -8 * h * sq096 h := by
  rw [colOf_1, colOf_2]; exact (restrictions_and_normalization024 h h0 h1).1.1.2.2.2.2.2.2.1
theorem ent_2_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 2) (colOf 0) = -4 * sq096 h * (1 + h ^ 2) / h ^ 2 := by
  rw [colOf_2, colOf_0]; exact (restrictions_and_normalization024 h h0 h1).1.1.2.2.2.2.2.1
theorem ent_2_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 2) (colOf 1) = -8 * h * sq096 h := by
  rw [colOf_2, colOf_1]; exact (restrictions_and_normalization024 h h0 h1).1.1.2.2.2.2.2.2.2.1
theorem ent_2_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 2) (colOf 2) = (8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) / (h ^ 2 * (1 - h ^ 2)) := by
  rw [colOf_2]; exact (restrictions_and_normalization024 h h0 h1).1.1.2.2.2.2.2.2.2.2
theorem ent_3_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 3) (colOf 3) = 2 * (1 - h ^ 2) / h ^ 2 := by
  rw [colOf_3]; exact (restrictions_and_normalization024 h h0 h1).1.2.1.1
theorem ent_3_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 3) (colOf 4) = -4 * h := by
  rw [colOf_3, colOf_4]; exact (restrictions_and_normalization024 h h0 h1).1.2.1.2.1
theorem ent_3_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 3) (colOf 5) = -4 * sq096 h * (1 + h ^ 2) / h ^ 2 := by
  rw [colOf_3, colOf_5]; exact (restrictions_and_normalization024 h h0 h1).1.2.1.2.2.2.2.1
theorem ent_4_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 4) (colOf 3) = -4 * h := by
  rw [colOf_4, colOf_3]; exact (restrictions_and_normalization024 h h0 h1).1.2.1.2.2.1
theorem ent_4_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 4) (colOf 4) = (4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2 := by
  rw [colOf_4]; exact (restrictions_and_normalization024 h h0 h1).1.2.1.2.2.2.1
theorem ent_4_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 4) (colOf 5) = -8 * h * sq096 h := by
  rw [colOf_4, colOf_5]; exact (restrictions_and_normalization024 h h0 h1).1.2.1.2.2.2.2.2.2.1
theorem ent_5_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 5) (colOf 3) = -4 * sq096 h * (1 + h ^ 2) / h ^ 2 := by
  rw [colOf_5, colOf_3]; exact (restrictions_and_normalization024 h h0 h1).1.2.1.2.2.2.2.2.1
theorem ent_5_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 5) (colOf 4) = -8 * h * sq096 h := by
  rw [colOf_5, colOf_4]; exact (restrictions_and_normalization024 h h0 h1).1.2.1.2.2.2.2.2.2.2.1
theorem ent_5_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 5) (colOf 5) = (8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) / (h ^ 2 * (1 - h ^ 2)) := by
  rw [colOf_5]; exact (restrictions_and_normalization024 h h0 h1).1.2.1.2.2.2.2.2.2.2.2
theorem ent_6_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 6) (colOf 6) = 2 * (1 - h ^ 2) / h ^ 2 := by
  rw [colOf_6]; exact ((restrictions_and_normalization024 h h0 h1).2.1 0 0).1.trans rfl
theorem ent_6_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 6) (colOf 7) = 0 := by
  rw [colOf_6, colOf_7]; exact ((restrictions_and_normalization024 h h0 h1).2.1 0 1).1.trans rfl
theorem ent_6_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 6) (colOf 8) = -4 * h := by
  rw [colOf_6, colOf_8]; exact ((restrictions_and_normalization024 h h0 h1).2.1 0 2).1.trans rfl
theorem ent_7_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 7) (colOf 6) = 0 := by
  rw [colOf_7, colOf_6]; exact ((restrictions_and_normalization024 h h0 h1).2.1 1 0).1.trans rfl
theorem ent_7_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 7) (colOf 7) = (2 - 3 * h ^ 2 + 2 * h ^ 4) / (h ^ 2 * (1 - h ^ 2)) := by
  rw [colOf_7]; exact ((restrictions_and_normalization024 h h0 h1).2.1 1 1).1.trans rfl
theorem ent_7_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 7) (colOf 8) = 4 * sq096 h * (1 + h ^ 2) / h ^ 2 := by
  rw [colOf_7, colOf_8]; exact ((restrictions_and_normalization024 h h0 h1).2.1 1 2).1.trans rfl
theorem ent_8_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 8) (colOf 6) = -4 * h := by
  rw [colOf_8, colOf_6]; exact ((restrictions_and_normalization024 h h0 h1).2.1 2 0).1.trans rfl
theorem ent_8_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 8) (colOf 7) = 4 * sq096 h * (1 + h ^ 2) / h ^ 2 := by
  rw [colOf_8, colOf_7]; exact ((restrictions_and_normalization024 h h0 h1).2.1 2 1).1.trans rfl
theorem ent_8_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 8) (colOf 8) = 8 / h ^ 2 := by
  rw [colOf_8]; exact ((restrictions_and_normalization024 h h0 h1).2.1 2 2).1.trans rfl
theorem ent_9_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 9) (colOf 9) = 2 * (1 - h ^ 2) / h ^ 2 := by
  rw [colOf_9]; exact ((restrictions_and_normalization024 h h0 h1).2.1 0 0).2.trans rfl
theorem ent_9_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 9) (colOf 10) = 0 := by
  rw [colOf_9, colOf_10]; exact ((restrictions_and_normalization024 h h0 h1).2.1 0 1).2.trans rfl
theorem ent_9_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 9) (colOf 11) = 4 * h := by
  rw [colOf_9, colOf_11]; exact ((restrictions_and_normalization024 h h0 h1).2.1 0 2).2.trans rfl
theorem ent_10_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 10) (colOf 9) = 0 := by
  rw [colOf_10, colOf_9]; exact ((restrictions_and_normalization024 h h0 h1).2.1 1 0).2.trans rfl
theorem ent_10_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 10) (colOf 10) = (2 - 3 * h ^ 2 + 2 * h ^ 4) / (h ^ 2 * (1 - h ^ 2)) := by
  rw [colOf_10]; exact ((restrictions_and_normalization024 h h0 h1).2.1 1 1).2.trans rfl
theorem ent_10_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 10) (colOf 11) = 4 * sq096 h * (1 + h ^ 2) / h ^ 2 := by
  rw [colOf_10, colOf_11]; exact ((restrictions_and_normalization024 h h0 h1).2.1 1 2).2.trans rfl
theorem ent_11_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 11) (colOf 9) = 4 * h := by
  rw [colOf_11, colOf_9]; exact ((restrictions_and_normalization024 h h0 h1).2.1 2 0).2.trans rfl
theorem ent_11_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 11) (colOf 10) = 4 * sq096 h * (1 + h ^ 2) / h ^ 2 := by
  rw [colOf_11, colOf_10]; exact ((restrictions_and_normalization024 h h0 h1).2.1 2 1).2.trans rfl
theorem ent_11_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 11) (colOf 11) = 8 / h ^ 2 := by
  rw [colOf_11]; exact ((restrictions_and_normalization024 h h0 h1).2.1 2 2).2.trans rfl
theorem ent_12_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 12) (colOf 12) = (4 + 4*h^2 + 8*h^4) / h^2 := by
  rw [colOf_12]; exact (restrictions_and_normalization024 h h0 h1).1.2.2.2.1.1
theorem ent_12_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 12) (colOf 13) = -8 * h * sq096 h := by
  rw [colOf_12, colOf_13]; exact (restrictions_and_normalization024 h h0 h1).1.2.2.2.1.2.2.1
theorem ent_13_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 13) (colOf 12) = -8 * h * sq096 h := by
  rw [colOf_13, colOf_12]; exact (restrictions_and_normalization024 h h0 h1).1.2.2.2.1.2.2.2.1
theorem ent_13_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 13) (colOf 13) = (14 - 20*h^2 + 8*h^4) / (1 - h^2) := by
  rw [colOf_13]; exact (restrictions_and_normalization024 h h0 h1).1.2.2.2.1.2.1
theorem ent_14_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 14) (colOf 14) = (4 + 4*h^2 + 8*h^4) / h^2 := by
  rw [colOf_14]; exact (restrictions_and_normalization024 h h0 h1).1.2.2.2.1.2.2.2.2.1
theorem ent_14_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 14) (colOf 15) = -8 * h * sq096 h := by
  rw [colOf_14, colOf_15]; exact (restrictions_and_normalization024 h h0 h1).1.2.2.2.1.2.2.2.2.2.2.1
theorem ent_15_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 15) (colOf 14) = -8 * h * sq096 h := by
  rw [colOf_15, colOf_14]; exact (restrictions_and_normalization024 h h0 h1).1.2.2.2.1.2.2.2.2.2.2.2
theorem ent_15_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 15) (colOf 15) = (14 - 20*h^2 + 8*h^4) / (1 - h^2) := by
  rw [colOf_15]; exact (restrictions_and_normalization024 h h0 h1).1.2.2.2.1.2.2.2.2.2.1
theorem ent_16_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 16) (colOf 16) = (2 - 3*h^2 + 2*h^4) / (h^2 * (1 - h^2)) := by
  rw [colOf_16]; exact (scalars026 h h0 h1).1
theorem ent_17_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 17) (colOf 17) = (2 - 3*h^2 + 2*h^4) / (h^2 * (1 - h^2)) := by
  rw [colOf_17]; exact (scalars026 h h0 h1).2.1
theorem ent_18_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 18) (colOf 18) = (4 - 2*h^2) / (h^2 * (1 - h^2)) := by
  rw [colOf_18]; exact (scalars026 h h0 h1).2.2.1
theorem ent_19_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 19) (colOf 19) = (4 + 6*h^2 - 8*h^4) / (h^2 * (1 - h^2)) := by
  rw [colOf_19]; exact (scalars026 h h0 h1).2.2.2.1
theorem ent_20_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 20) (colOf 20) = (4 + 6*h^2 - 8*h^4) / (h^2 * (1 - h^2)) := by
  rw [colOf_20]; exact (scalars026 h h0 h1).2.2.2.2.1
theorem ent_21_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 21) (colOf 21) = (4 - 2*h^2) / (h^2 * (1 - h^2)) := by
  rw [colOf_21]; exact (scalars026 h h0 h1).2.2.2.2.2.1
theorem ent_22_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 22) (colOf 22) = 8 := by
  rw [colOf_22]; exact (scalars026 h h0 h1).2.2.2.2.2.2.1
theorem ent_23_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (colOf 23) (colOf 23) = 8 := by
  rw [colOf_23]; exact (scalars026 h h0 h1).2.2.2.2.2.2.2

/-! ## 3. The 24 rows: cross-block pairings vanish (accepted 020), same-block entries evaluate -/
theorem row_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 0 z * (selOf l z * B012 h (colOf 0) (colOf l))
      = selOf 0 z * (selOf 0 z * (2 * (1 - h ^ 2) / h ^ 2) + selOf 1 z * (-4 * h) + selOf 2 z * (-4 * sq096 h * (1 + h ^ 2) / h ^ 2)) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_0_0 h h0 h1, ent_0_1 h h0 h1, ent_0_2 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 1 z * (selOf l z * B012 h (colOf 1) (colOf l))
      = selOf 1 z * (selOf 0 z * (-4 * h) + selOf 1 z * ((4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2) + selOf 2 z * (-8 * h * sq096 h)) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_1_0 h h0 h1, ent_1_1 h h0 h1, ent_1_2 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 2 z * (selOf l z * B012 h (colOf 2) (colOf l))
      = selOf 2 z * (selOf 0 z * (-4 * sq096 h * (1 + h ^ 2) / h ^ 2) + selOf 1 z * (-8 * h * sq096 h) + selOf 2 z * ((8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) / (h ^ 2 * (1 - h ^ 2)))) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_2_0 h h0 h1, ent_2_1 h h0 h1, ent_2_2 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 3 z * (selOf l z * B012 h (colOf 3) (colOf l))
      = selOf 3 z * (selOf 3 z * (2 * (1 - h ^ 2) / h ^ 2) + selOf 4 z * (-4 * h) + selOf 5 z * (-4 * sq096 h * (1 + h ^ 2) / h ^ 2)) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_3_3 h h0 h1, ent_3_4 h h0 h1, ent_3_5 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 4 z * (selOf l z * B012 h (colOf 4) (colOf l))
      = selOf 4 z * (selOf 3 z * (-4 * h) + selOf 4 z * ((4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2) + selOf 5 z * (-8 * h * sq096 h)) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_4_3 h h0 h1, ent_4_4 h h0 h1, ent_4_5 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 5 z * (selOf l z * B012 h (colOf 5) (colOf l))
      = selOf 5 z * (selOf 3 z * (-4 * sq096 h * (1 + h ^ 2) / h ^ 2) + selOf 4 z * (-8 * h * sq096 h) + selOf 5 z * ((8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) / (h ^ 2 * (1 - h ^ 2)))) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_5_3 h h0 h1, ent_5_4 h h0 h1, ent_5_5 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 6 z * (selOf l z * B012 h (colOf 6) (colOf l))
      = selOf 6 z * (selOf 6 z * (2 * (1 - h ^ 2) / h ^ 2) + selOf 7 z * (0) + selOf 8 z * (-4 * h)) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_6_6 h h0 h1, ent_6_7 h h0 h1, ent_6_8 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 7 z * (selOf l z * B012 h (colOf 7) (colOf l))
      = selOf 7 z * (selOf 6 z * (0) + selOf 7 z * ((2 - 3 * h ^ 2 + 2 * h ^ 4) / (h ^ 2 * (1 - h ^ 2))) + selOf 8 z * (4 * sq096 h * (1 + h ^ 2) / h ^ 2)) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_7_6 h h0 h1, ent_7_7 h h0 h1, ent_7_8 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 8 z * (selOf l z * B012 h (colOf 8) (colOf l))
      = selOf 8 z * (selOf 6 z * (-4 * h) + selOf 7 z * (4 * sq096 h * (1 + h ^ 2) / h ^ 2) + selOf 8 z * (8 / h ^ 2)) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_8_6 h h0 h1, ent_8_7 h h0 h1, ent_8_8 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 9 z * (selOf l z * B012 h (colOf 9) (colOf l))
      = selOf 9 z * (selOf 9 z * (2 * (1 - h ^ 2) / h ^ 2) + selOf 10 z * (0) + selOf 11 z * (4 * h)) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_9_9 h h0 h1, ent_9_10 h h0 h1, ent_9_11 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 10 z * (selOf l z * B012 h (colOf 10) (colOf l))
      = selOf 10 z * (selOf 9 z * (0) + selOf 10 z * ((2 - 3 * h ^ 2 + 2 * h ^ 4) / (h ^ 2 * (1 - h ^ 2))) + selOf 11 z * (4 * sq096 h * (1 + h ^ 2) / h ^ 2)) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_10_9 h h0 h1, ent_10_10 h h0 h1, ent_10_11 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 11 z * (selOf l z * B012 h (colOf 11) (colOf l))
      = selOf 11 z * (selOf 9 z * (4 * h) + selOf 10 z * (4 * sq096 h * (1 + h ^ 2) / h ^ 2) + selOf 11 z * (8 / h ^ 2)) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_11_9 h h0 h1, ent_11_10 h h0 h1, ent_11_11 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 12 z * (selOf l z * B012 h (colOf 12) (colOf l))
      = selOf 12 z * (selOf 12 z * ((4 + 4*h^2 + 8*h^4) / h^2) + selOf 13 z * (-8 * h * sq096 h)) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_12_12 h h0 h1, ent_12_13 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 13 z * (selOf l z * B012 h (colOf 13) (colOf l))
      = selOf 13 z * (selOf 12 z * (-8 * h * sq096 h) + selOf 13 z * ((14 - 20*h^2 + 8*h^4) / (1 - h^2))) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_13_12 h h0 h1, ent_13_13 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 14 z * (selOf l z * B012 h (colOf 14) (colOf l))
      = selOf 14 z * (selOf 14 z * ((4 + 4*h^2 + 8*h^4) / h^2) + selOf 15 z * (-8 * h * sq096 h)) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_14_14 h h0 h1, ent_14_15 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 15 z * (selOf l z * B012 h (colOf 15) (colOf l))
      = selOf 15 z * (selOf 14 z * (-8 * h * sq096 h) + selOf 15 z * ((14 - 20*h^2 + 8*h^4) / (1 - h^2))) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_15_14 h h0 h1, ent_15_15 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 16 z * (selOf l z * B012 h (colOf 16) (colOf l))
      = selOf 16 z * (selOf 16 z * ((2 - 3*h^2 + 2*h^4) / (h^2 * (1 - h^2)))) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_16_16 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 17 z * (selOf l z * B012 h (colOf 17) (colOf l))
      = selOf 17 z * (selOf 17 z * ((2 - 3*h^2 + 2*h^4) / (h^2 * (1 - h^2)))) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_17_17 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 18 z * (selOf l z * B012 h (colOf 18) (colOf l))
      = selOf 18 z * (selOf 18 z * ((4 - 2*h^2) / (h^2 * (1 - h^2)))) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_18_18 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 19 z * (selOf l z * B012 h (colOf 19) (colOf l))
      = selOf 19 z * (selOf 19 z * ((4 + 6*h^2 - 8*h^4) / (h^2 * (1 - h^2)))) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_19_19 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 20 z * (selOf l z * B012 h (colOf 20) (colOf l))
      = selOf 20 z * (selOf 20 z * ((4 + 6*h^2 - 8*h^4) / (h^2 * (1 - h^2)))) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_20_20 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 21 z * (selOf l z * B012 h (colOf 21) (colOf l))
      = selOf 21 z * (selOf 21 z * ((4 - 2*h^2) / (h^2 * (1 - h^2)))) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_21_21 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 22 z * (selOf l z * B012 h (colOf 22) (colOf l))
      = selOf 22 z * (selOf 22 z * (8)) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_22_22 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring
theorem row_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    ∑ l : Fin 24, selOf 23 z * (selOf l z * B012 h (colOf 23) (colOf l))
      = selOf 23 z * (selOf 23 z * (8)) := by
  rw [expand24]
  simp (disch := decide) only [cross_complete020 h h0 h1, ent_23_23 h h0 h1, mul_zero, add_zero, zero_add]
  all_goals ring

/-! ## 4. Bilinear expansion over the Finset reconstruction (accepted 025 bilinearity) -/
theorem Q_expand026 (h : ℝ) (z : Fin 24 → ℝ) :
    Q012 h z = ∑ k : Fin 24, ∑ l : Fin 24, selOf k z * (selOf l z * B012 h (colOf k) (colOf l)) := by
  have hz := reconstruction026 z
  have e := B012_bilin h (fun k i => selOf k z * colOf k i) (fun l j => selOf l z * colOf l j)
  simp only [B012_smul_left, B012_smul_right] at e
  unfold Q012
  conv_lhs => rw [hz]
  rw [e]
  exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))

/-- **Z0-DEC-QA: the universal literal raw quadratic identity (STATEMENT014 §6).**
For EVERY `z : Fin 24 → ℝ` and `0 < h < 1`, the raw form `Q012 h z = zᵀ R096(h) z` equals the sum of
the fourteen block forms with the selectors of §1 and the literal M, N, N', P, e, f, g, 8 entries.
Blocks in order: FI-A (M), FI-B (M), FII-T (N), FII-T' (N'), P1 (P), P2 (P), E0 (e), E21 (e),
A1 (f), A2 (g), B1 (g), B2 (f), C (8), D (8).  Both ordered within-block cross entries are kept. -/
theorem raw_quadratic026 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    Q012 h z
      = (sel_a0 z * sel_a0 z * (2 * (1 - h ^ 2) / h ^ 2) + sel_a0 z * sel_a1 z * (-4 * h) + sel_a0 z * sel_a2 z * (-4 * sq096 h * (1 + h ^ 2) / h ^ 2) + sel_a1 z * sel_a0 z * (-4 * h) + sel_a1 z * sel_a1 z * ((4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2) + sel_a1 z * sel_a2 z * (-8 * h * sq096 h) + sel_a2 z * sel_a0 z * (-4 * sq096 h * (1 + h ^ 2) / h ^ 2) + sel_a2 z * sel_a1 z * (-8 * h * sq096 h) + sel_a2 z * sel_a2 z * ((8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) / (h ^ 2 * (1 - h ^ 2))))
      + (sel_b0 z * sel_b0 z * (2 * (1 - h ^ 2) / h ^ 2) + sel_b0 z * sel_b1 z * (-4 * h) + sel_b0 z * sel_b2 z * (-4 * sq096 h * (1 + h ^ 2) / h ^ 2) + sel_b1 z * sel_b0 z * (-4 * h) + sel_b1 z * sel_b1 z * ((4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2) + sel_b1 z * sel_b2 z * (-8 * h * sq096 h) + sel_b2 z * sel_b0 z * (-4 * sq096 h * (1 + h ^ 2) / h ^ 2) + sel_b2 z * sel_b1 z * (-8 * h * sq096 h) + sel_b2 z * sel_b2 z * ((8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) / (h ^ 2 * (1 - h ^ 2))))
      + (sel_t0 z * sel_t0 z * (2 * (1 - h ^ 2) / h ^ 2) + sel_t0 z * sel_t1 z * (0) + sel_t0 z * sel_t2 z * (-4 * h) + sel_t1 z * sel_t0 z * (0) + sel_t1 z * sel_t1 z * ((2 - 3 * h ^ 2 + 2 * h ^ 4) / (h ^ 2 * (1 - h ^ 2))) + sel_t1 z * sel_t2 z * (4 * sq096 h * (1 + h ^ 2) / h ^ 2) + sel_t2 z * sel_t0 z * (-4 * h) + sel_t2 z * sel_t1 z * (4 * sq096 h * (1 + h ^ 2) / h ^ 2) + sel_t2 z * sel_t2 z * (8 / h ^ 2))
      + (sel_tp0 z * sel_tp0 z * (2 * (1 - h ^ 2) / h ^ 2) + sel_tp0 z * sel_tp1 z * (0) + sel_tp0 z * sel_tp2 z * (4 * h) + sel_tp1 z * sel_tp0 z * (0) + sel_tp1 z * sel_tp1 z * ((2 - 3 * h ^ 2 + 2 * h ^ 4) / (h ^ 2 * (1 - h ^ 2))) + sel_tp1 z * sel_tp2 z * (4 * sq096 h * (1 + h ^ 2) / h ^ 2) + sel_tp2 z * sel_tp0 z * (4 * h) + sel_tp2 z * sel_tp1 z * (4 * sq096 h * (1 + h ^ 2) / h ^ 2) + sel_tp2 z * sel_tp2 z * (8 / h ^ 2))
      + (sel_u1 z * sel_u1 z * ((4 + 4*h^2 + 8*h^4) / h^2) + sel_u1 z * sel_v1 z * (-8 * h * sq096 h) + sel_v1 z * sel_u1 z * (-8 * h * sq096 h) + sel_v1 z * sel_v1 z * ((14 - 20*h^2 + 8*h^4) / (1 - h^2)))
      + (sel_u2 z * sel_u2 z * ((4 + 4*h^2 + 8*h^4) / h^2) + sel_u2 z * sel_v2 z * (-8 * h * sq096 h) + sel_v2 z * sel_u2 z * (-8 * h * sq096 h) + sel_v2 z * sel_v2 z * ((14 - 20*h^2 + 8*h^4) / (1 - h^2)))
      + (sel_s0 z * sel_s0 z * ((2 - 3*h^2 + 2*h^4) / (h^2 * (1 - h^2))))
      + (sel_s21 z * sel_s21 z * ((2 - 3*h^2 + 2*h^4) / (h^2 * (1 - h^2))))
      + (sel_ap z * sel_ap z * ((4 - 2*h^2) / (h^2 * (1 - h^2))))
      + (sel_am z * sel_am z * ((4 + 6*h^2 - 8*h^4) / (h^2 * (1 - h^2))))
      + (sel_bp z * sel_bp z * ((4 + 6*h^2 - 8*h^4) / (h^2 * (1 - h^2))))
      + (sel_bm z * sel_bm z * ((4 - 2*h^2) / (h^2 * (1 - h^2))))
      + (sel_ga z * sel_ga z * (8))
      + (sel_de z * sel_de z * (8)) := by
  rw [Q_expand026, expand24]
  simp only [row_0 h h0 h1 z, row_1 h h0 h1 z, row_2 h h0 h1 z, row_3 h h0 h1 z, row_4 h h0 h1 z, row_5 h h0 h1 z, row_6 h h0 h1 z, row_7 h h0 h1 z, row_8 h h0 h1 z, row_9 h h0 h1 z, row_10 h h0 h1 z, row_11 h h0 h1 z, row_12 h h0 h1 z, row_13 h h0 h1 z, row_14 h h0 h1 z, row_15 h h0 h1 z, row_16 h h0 h1 z, row_17 h h0 h1 z, row_18 h h0 h1 z, row_19 h h0 h1 z, row_20 h h0 h1 z, row_21 h h0 h1 z, row_22 h h0 h1 z, row_23 h h0 h1 z]
  simp only [selOf_0, selOf_1, selOf_2, selOf_3, selOf_4, selOf_5, selOf_6, selOf_7, selOf_8, selOf_9, selOf_10, selOf_11, selOf_12, selOf_13, selOf_14, selOf_15, selOf_16, selOf_17, selOf_18, selOf_19, selOf_20, selOf_21, selOf_22, selOf_23]
  ring

end KWRawQuadratic026
