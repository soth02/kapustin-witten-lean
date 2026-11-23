import Dense04TableValues
import Dense04RawValues
import Dense04Operators

set_option autoImplicit false

open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal

namespace CPhysUnit557DenseRows04Polynomial275

@[simp] theorem fin8_val_0' : (0 : Fin 8).val = 0 := rfl
@[simp] theorem fin8_val_1' : (1 : Fin 8).val = 1 := rfl
@[simp] theorem fin8_val_2' : (2 : Fin 8).val = 2 := rfl
@[simp] theorem fin8_val_3' : (3 : Fin 8).val = 3 := rfl
@[simp] theorem fin8_val_4' : (4 : Fin 8).val = 4 := rfl
@[simp] theorem fin8_val_5' : (5 : Fin 8).val = 5 := rfl
@[simp] theorem fin8_val_6' : (6 : Fin 8).val = 6 := rfl
@[simp] theorem fin8_val_7' : (7 : Fin 8).val = 7 := rfl


set_option maxHeartbeats 600000 in
theorem entry_28_1 (z : ℝ) : Q z 28 1 = Pc z 28 1 := by
  have hA : A48 z 28 1 = A_loc z 1 6 0 := by
    rw [A48_eq_embed]
    exact (embed_row28_ite (A_loc z) 1).trans rfl
  have hB : B48 z 28 1 = B_loc z 1 6 0 := by
    rw [B48_eq_embed]
    exact (embed_row28_ite (B_loc z) 1).trans rfl
  have hAA : (A48 z * A48 z) 28 1 =
      A_loc z 1 6 0 * A_loc z 1 0 0 + A_loc z 1 6 1 * A_loc z 1 1 0 +
      A_loc z 1 6 2 * A_loc z 1 2 0 + A_loc z 1 6 3 * A_loc z 1 3 0 +
      A_loc z 1 6 4 * A_loc z 1 4 0 + A_loc z 1 6 5 * A_loc z 1 5 0 +
      A_loc z 1 6 6 * A_loc z 1 6 0 + A_loc z 1 6 7 * A_loc z 1 7 0 +
      A_loc z 1 6 8 * A_loc z 1 8 0 + A_loc z 1 6 9 * A_loc z 1 9 0 := by
    rw [A48_eq_embed]
    exact embed_mul_28_1 (A_loc z) (A_loc z)
  rw [Q_28_1, Pc_decomp, P_op_28_1, hA, hB, LA_28_1, hAA, A_loc_1_6_0, A_loc_1_6_1, A_loc_1_6_2, A_loc_1_6_3, A_loc_1_6_4, A_loc_1_6_5, A_loc_1_6_6, A_loc_1_6_7, A_loc_1_6_8, A_loc_1_6_9, A_loc_1_0_0, A_loc_1_1_0, A_loc_1_2_0, A_loc_1_3_0, A_loc_1_4_0, A_loc_1_5_0, A_loc_1_7_0, A_loc_1_8_0, A_loc_1_9_0, B_loc_1_6_0]
  dsimp only [qp_28_1, B557.pev, α, δ, d, b, k, e,
    fin8_val_0', fin8_val_1', fin8_val_2', fin8_val_3',
    fin8_val_4', fin8_val_5', fin8_val_6', fin8_val_7']
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem entry_28_5 (z : ℝ) : Q z 28 5 = Pc z 28 5 := by
  have hA : A48 z 28 5 = A_loc z 1 6 1 := by
    rw [A48_eq_embed]
    exact (embed_row28_ite (A_loc z) 5).trans rfl
  have hB : B48 z 28 5 = B_loc z 1 6 1 := by
    rw [B48_eq_embed]
    exact (embed_row28_ite (B_loc z) 5).trans rfl
  have hAA : (A48 z * A48 z) 28 5 =
      A_loc z 1 6 0 * A_loc z 1 0 1 + A_loc z 1 6 1 * A_loc z 1 1 1 +
      A_loc z 1 6 2 * A_loc z 1 2 1 + A_loc z 1 6 3 * A_loc z 1 3 1 +
      A_loc z 1 6 4 * A_loc z 1 4 1 + A_loc z 1 6 5 * A_loc z 1 5 1 +
      A_loc z 1 6 6 * A_loc z 1 6 1 + A_loc z 1 6 7 * A_loc z 1 7 1 +
      A_loc z 1 6 8 * A_loc z 1 8 1 + A_loc z 1 6 9 * A_loc z 1 9 1 := by
    rw [A48_eq_embed]
    exact embed_mul_28_5 (A_loc z) (A_loc z)
  rw [Q_28_5, Pc_decomp, P_op_28_5, hA, hB, LA_28_5, hAA, A_loc_1_6_0, A_loc_1_6_1, A_loc_1_6_2, A_loc_1_6_3, A_loc_1_6_4, A_loc_1_6_5, A_loc_1_6_6, A_loc_1_6_7, A_loc_1_6_8, A_loc_1_6_9, A_loc_1_0_1, A_loc_1_1_1, A_loc_1_2_1, A_loc_1_3_1, A_loc_1_4_1, A_loc_1_5_1, A_loc_1_7_1, A_loc_1_8_1, A_loc_1_9_1, B_loc_1_6_1]
  dsimp only [qp_28_5, B557.pev, α, δ, d, b, k, e,
    fin8_val_0', fin8_val_1', fin8_val_2', fin8_val_3',
    fin8_val_4', fin8_val_5', fin8_val_6', fin8_val_7']
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem entry_28_10 (z : ℝ) : Q z 28 10 = Pc z 28 10 := by
  have hA : A48 z 28 10 = A_loc z 1 6 2 := by
    rw [A48_eq_embed]
    exact (embed_row28_ite (A_loc z) 10).trans rfl
  have hB : B48 z 28 10 = B_loc z 1 6 2 := by
    rw [B48_eq_embed]
    exact (embed_row28_ite (B_loc z) 10).trans rfl
  have hAA : (A48 z * A48 z) 28 10 =
      A_loc z 1 6 0 * A_loc z 1 0 2 + A_loc z 1 6 1 * A_loc z 1 1 2 +
      A_loc z 1 6 2 * A_loc z 1 2 2 + A_loc z 1 6 3 * A_loc z 1 3 2 +
      A_loc z 1 6 4 * A_loc z 1 4 2 + A_loc z 1 6 5 * A_loc z 1 5 2 +
      A_loc z 1 6 6 * A_loc z 1 6 2 + A_loc z 1 6 7 * A_loc z 1 7 2 +
      A_loc z 1 6 8 * A_loc z 1 8 2 + A_loc z 1 6 9 * A_loc z 1 9 2 := by
    rw [A48_eq_embed]
    exact embed_mul_28_10 (A_loc z) (A_loc z)
  rw [Q_28_10, Pc_decomp, P_op_28_10, hA, hB, LA_28_10, hAA, A_loc_1_6_0, A_loc_1_6_1, A_loc_1_6_2, A_loc_1_6_3, A_loc_1_6_4, A_loc_1_6_5, A_loc_1_6_6, A_loc_1_6_7, A_loc_1_6_8, A_loc_1_6_9, A_loc_1_0_2, A_loc_1_1_2, A_loc_1_2_2, A_loc_1_3_2, A_loc_1_4_2, A_loc_1_5_2, A_loc_1_7_2, A_loc_1_8_2, A_loc_1_9_2, B_loc_1_6_2]
  dsimp only [qp_28_10, B557.pev, α, δ, d, b, k, e,
    fin8_val_0', fin8_val_1', fin8_val_2', fin8_val_3',
    fin8_val_4', fin8_val_5', fin8_val_6', fin8_val_7']
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem entry_28_15 (z : ℝ) : Q z 28 15 = Pc z 28 15 := by
  have hA : A48 z 28 15 = A_loc z 1 6 3 := by
    rw [A48_eq_embed]
    exact (embed_row28_ite (A_loc z) 15).trans rfl
  have hB : B48 z 28 15 = B_loc z 1 6 3 := by
    rw [B48_eq_embed]
    exact (embed_row28_ite (B_loc z) 15).trans rfl
  have hAA : (A48 z * A48 z) 28 15 =
      A_loc z 1 6 0 * A_loc z 1 0 3 + A_loc z 1 6 1 * A_loc z 1 1 3 +
      A_loc z 1 6 2 * A_loc z 1 2 3 + A_loc z 1 6 3 * A_loc z 1 3 3 +
      A_loc z 1 6 4 * A_loc z 1 4 3 + A_loc z 1 6 5 * A_loc z 1 5 3 +
      A_loc z 1 6 6 * A_loc z 1 6 3 + A_loc z 1 6 7 * A_loc z 1 7 3 +
      A_loc z 1 6 8 * A_loc z 1 8 3 + A_loc z 1 6 9 * A_loc z 1 9 3 := by
    rw [A48_eq_embed]
    exact embed_mul_28_15 (A_loc z) (A_loc z)
  rw [Q_28_15, Pc_decomp, P_op_28_15, hA, hB, LA_28_15, hAA, A_loc_1_6_0, A_loc_1_6_1, A_loc_1_6_2, A_loc_1_6_3, A_loc_1_6_4, A_loc_1_6_5, A_loc_1_6_6, A_loc_1_6_7, A_loc_1_6_8, A_loc_1_6_9, A_loc_1_0_3, A_loc_1_1_3, A_loc_1_2_3, A_loc_1_3_3, A_loc_1_4_3, A_loc_1_5_3, A_loc_1_7_3, A_loc_1_8_3, A_loc_1_9_3, B_loc_1_6_3]
  dsimp only [qp_28_15, B557.pev, α, δ, d, b, k, e,
    fin8_val_0', fin8_val_1', fin8_val_2', fin8_val_3',
    fin8_val_4', fin8_val_5', fin8_val_6', fin8_val_7']
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem entry_28_20 (z : ℝ) : Q z 28 20 = Pc z 28 20 := by
  have hA : A48 z 28 20 = A_loc z 1 6 4 := by
    rw [A48_eq_embed]
    exact (embed_row28_ite (A_loc z) 20).trans rfl
  have hB : B48 z 28 20 = B_loc z 1 6 4 := by
    rw [B48_eq_embed]
    exact (embed_row28_ite (B_loc z) 20).trans rfl
  have hAA : (A48 z * A48 z) 28 20 =
      A_loc z 1 6 0 * A_loc z 1 0 4 + A_loc z 1 6 1 * A_loc z 1 1 4 +
      A_loc z 1 6 2 * A_loc z 1 2 4 + A_loc z 1 6 3 * A_loc z 1 3 4 +
      A_loc z 1 6 4 * A_loc z 1 4 4 + A_loc z 1 6 5 * A_loc z 1 5 4 +
      A_loc z 1 6 6 * A_loc z 1 6 4 + A_loc z 1 6 7 * A_loc z 1 7 4 +
      A_loc z 1 6 8 * A_loc z 1 8 4 + A_loc z 1 6 9 * A_loc z 1 9 4 := by
    rw [A48_eq_embed]
    exact embed_mul_28_20 (A_loc z) (A_loc z)
  rw [Q_28_20, Pc_decomp, P_op_28_20, hA, hB, LA_28_20, hAA, A_loc_1_6_0, A_loc_1_6_1, A_loc_1_6_2, A_loc_1_6_3, A_loc_1_6_4, A_loc_1_6_5, A_loc_1_6_6, A_loc_1_6_7, A_loc_1_6_8, A_loc_1_6_9, A_loc_1_0_4, A_loc_1_1_4, A_loc_1_2_4, A_loc_1_3_4, A_loc_1_4_4, A_loc_1_5_4, A_loc_1_7_4, A_loc_1_8_4, A_loc_1_9_4, B_loc_1_6_4]
  dsimp only [qp_28_20, B557.pev, α, δ, d, b, k, e,
    fin8_val_0', fin8_val_1', fin8_val_2', fin8_val_3',
    fin8_val_4', fin8_val_5', fin8_val_6', fin8_val_7']
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem entry_28_26 (z : ℝ) : Q z 28 26 = Pc z 28 26 := by
  have hA : A48 z 28 26 = A_loc z 1 6 5 := by
    rw [A48_eq_embed]
    exact (embed_row28_ite (A_loc z) 26).trans rfl
  have hB : B48 z 28 26 = B_loc z 1 6 5 := by
    rw [B48_eq_embed]
    exact (embed_row28_ite (B_loc z) 26).trans rfl
  have hAA : (A48 z * A48 z) 28 26 =
      A_loc z 1 6 0 * A_loc z 1 0 5 + A_loc z 1 6 1 * A_loc z 1 1 5 +
      A_loc z 1 6 2 * A_loc z 1 2 5 + A_loc z 1 6 3 * A_loc z 1 3 5 +
      A_loc z 1 6 4 * A_loc z 1 4 5 + A_loc z 1 6 5 * A_loc z 1 5 5 +
      A_loc z 1 6 6 * A_loc z 1 6 5 + A_loc z 1 6 7 * A_loc z 1 7 5 +
      A_loc z 1 6 8 * A_loc z 1 8 5 + A_loc z 1 6 9 * A_loc z 1 9 5 := by
    rw [A48_eq_embed]
    exact embed_mul_28_26 (A_loc z) (A_loc z)
  rw [Q_28_26, Pc_decomp, P_op_28_26, hA, hB, LA_28_26, hAA, A_loc_1_6_0, A_loc_1_6_1, A_loc_1_6_2, A_loc_1_6_3, A_loc_1_6_4, A_loc_1_6_5, A_loc_1_6_6, A_loc_1_6_7, A_loc_1_6_8, A_loc_1_6_9, A_loc_1_0_5, A_loc_1_1_5, A_loc_1_2_5, A_loc_1_3_5, A_loc_1_4_5, A_loc_1_5_5, A_loc_1_7_5, A_loc_1_8_5, A_loc_1_9_5, B_loc_1_6_5]
  dsimp only [qp_28_26, B557.pev, α, δ, d, b, k, e,
    fin8_val_0', fin8_val_1', fin8_val_2', fin8_val_3',
    fin8_val_4', fin8_val_5', fin8_val_6', fin8_val_7']
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem entry_28_28 (z : ℝ) : Q z 28 28 = Pc z 28 28 := by
  have hA : A48 z 28 28 = A_loc z 1 6 6 := by
    rw [A48_eq_embed]
    exact (embed_row28_ite (A_loc z) 28).trans rfl
  have hB : B48 z 28 28 = B_loc z 1 6 6 := by
    rw [B48_eq_embed]
    exact (embed_row28_ite (B_loc z) 28).trans rfl
  have hAA : (A48 z * A48 z) 28 28 =
      A_loc z 1 6 0 * A_loc z 1 0 6 + A_loc z 1 6 1 * A_loc z 1 1 6 +
      A_loc z 1 6 2 * A_loc z 1 2 6 + A_loc z 1 6 3 * A_loc z 1 3 6 +
      A_loc z 1 6 4 * A_loc z 1 4 6 + A_loc z 1 6 5 * A_loc z 1 5 6 +
      A_loc z 1 6 6 * A_loc z 1 6 6 + A_loc z 1 6 7 * A_loc z 1 7 6 +
      A_loc z 1 6 8 * A_loc z 1 8 6 + A_loc z 1 6 9 * A_loc z 1 9 6 := by
    rw [A48_eq_embed]
    exact embed_mul_28_28 (A_loc z) (A_loc z)
  rw [Q_28_28, Pc_decomp, P_op_28_28, hA, hB, LA_28_28, hAA, A_loc_1_6_0, A_loc_1_6_1, A_loc_1_6_2, A_loc_1_6_3, A_loc_1_6_4, A_loc_1_6_5, A_loc_1_6_6, A_loc_1_6_7, A_loc_1_6_8, A_loc_1_6_9, A_loc_1_0_6, A_loc_1_1_6, A_loc_1_2_6, A_loc_1_3_6, A_loc_1_4_6, A_loc_1_5_6, A_loc_1_7_6, A_loc_1_8_6, A_loc_1_9_6, B_loc_1_6_6]
  dsimp only [qp_28_28, B557.pev, α, δ, d, b, k, e,
    fin8_val_0', fin8_val_1', fin8_val_2', fin8_val_3',
    fin8_val_4', fin8_val_5', fin8_val_6', fin8_val_7']
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem entry_28_35 (z : ℝ) : Q z 28 35 = Pc z 28 35 := by
  have hA : A48 z 28 35 = A_loc z 1 6 7 := by
    rw [A48_eq_embed]
    exact (embed_row28_ite (A_loc z) 35).trans rfl
  have hB : B48 z 28 35 = B_loc z 1 6 7 := by
    rw [B48_eq_embed]
    exact (embed_row28_ite (B_loc z) 35).trans rfl
  have hAA : (A48 z * A48 z) 28 35 =
      A_loc z 1 6 0 * A_loc z 1 0 7 + A_loc z 1 6 1 * A_loc z 1 1 7 +
      A_loc z 1 6 2 * A_loc z 1 2 7 + A_loc z 1 6 3 * A_loc z 1 3 7 +
      A_loc z 1 6 4 * A_loc z 1 4 7 + A_loc z 1 6 5 * A_loc z 1 5 7 +
      A_loc z 1 6 6 * A_loc z 1 6 7 + A_loc z 1 6 7 * A_loc z 1 7 7 +
      A_loc z 1 6 8 * A_loc z 1 8 7 + A_loc z 1 6 9 * A_loc z 1 9 7 := by
    rw [A48_eq_embed]
    exact embed_mul_28_35 (A_loc z) (A_loc z)
  rw [Q_28_35, Pc_decomp, P_op_28_35, hA, hB, LA_28_35, hAA, A_loc_1_6_0, A_loc_1_6_1, A_loc_1_6_2, A_loc_1_6_3, A_loc_1_6_4, A_loc_1_6_5, A_loc_1_6_6, A_loc_1_6_7, A_loc_1_6_8, A_loc_1_6_9, A_loc_1_0_7, A_loc_1_1_7, A_loc_1_2_7, A_loc_1_3_7, A_loc_1_4_7, A_loc_1_5_7, A_loc_1_7_7, A_loc_1_8_7, A_loc_1_9_7, B_loc_1_6_7]
  dsimp only [qp_28_35, B557.pev, α, δ, d, b, k, e,
    fin8_val_0', fin8_val_1', fin8_val_2', fin8_val_3',
    fin8_val_4', fin8_val_5', fin8_val_6', fin8_val_7']
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem entry_28_36 (z : ℝ) : Q z 28 36 = Pc z 28 36 := by
  have hA : A48 z 28 36 = A_loc z 1 6 8 := by
    rw [A48_eq_embed]
    exact (embed_row28_ite (A_loc z) 36).trans rfl
  have hB : B48 z 28 36 = B_loc z 1 6 8 := by
    rw [B48_eq_embed]
    exact (embed_row28_ite (B_loc z) 36).trans rfl
  have hAA : (A48 z * A48 z) 28 36 =
      A_loc z 1 6 0 * A_loc z 1 0 8 + A_loc z 1 6 1 * A_loc z 1 1 8 +
      A_loc z 1 6 2 * A_loc z 1 2 8 + A_loc z 1 6 3 * A_loc z 1 3 8 +
      A_loc z 1 6 4 * A_loc z 1 4 8 + A_loc z 1 6 5 * A_loc z 1 5 8 +
      A_loc z 1 6 6 * A_loc z 1 6 8 + A_loc z 1 6 7 * A_loc z 1 7 8 +
      A_loc z 1 6 8 * A_loc z 1 8 8 + A_loc z 1 6 9 * A_loc z 1 9 8 := by
    rw [A48_eq_embed]
    exact embed_mul_28_36 (A_loc z) (A_loc z)
  rw [Q_28_36, Pc_decomp, P_op_28_36, hA, hB, LA_28_36, hAA, A_loc_1_6_0, A_loc_1_6_1, A_loc_1_6_2, A_loc_1_6_3, A_loc_1_6_4, A_loc_1_6_5, A_loc_1_6_6, A_loc_1_6_7, A_loc_1_6_8, A_loc_1_6_9, A_loc_1_0_8, A_loc_1_1_8, A_loc_1_2_8, A_loc_1_3_8, A_loc_1_4_8, A_loc_1_5_8, A_loc_1_7_8, A_loc_1_8_8, A_loc_1_9_8, B_loc_1_6_8]
  dsimp only [qp_28_36, B557.pev, α, δ, d, b, k, e,
    fin8_val_0', fin8_val_1', fin8_val_2', fin8_val_3',
    fin8_val_4', fin8_val_5', fin8_val_6', fin8_val_7']
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem entry_28_43 (z : ℝ) : Q z 28 43 = Pc z 28 43 := by
  have hA : A48 z 28 43 = A_loc z 1 6 9 := by
    rw [A48_eq_embed]
    exact (embed_row28_ite (A_loc z) 43).trans rfl
  have hB : B48 z 28 43 = B_loc z 1 6 9 := by
    rw [B48_eq_embed]
    exact (embed_row28_ite (B_loc z) 43).trans rfl
  have hAA : (A48 z * A48 z) 28 43 =
      A_loc z 1 6 0 * A_loc z 1 0 9 + A_loc z 1 6 1 * A_loc z 1 1 9 +
      A_loc z 1 6 2 * A_loc z 1 2 9 + A_loc z 1 6 3 * A_loc z 1 3 9 +
      A_loc z 1 6 4 * A_loc z 1 4 9 + A_loc z 1 6 5 * A_loc z 1 5 9 +
      A_loc z 1 6 6 * A_loc z 1 6 9 + A_loc z 1 6 7 * A_loc z 1 7 9 +
      A_loc z 1 6 8 * A_loc z 1 8 9 + A_loc z 1 6 9 * A_loc z 1 9 9 := by
    rw [A48_eq_embed]
    exact embed_mul_28_43 (A_loc z) (A_loc z)
  rw [Q_28_43, Pc_decomp, P_op_28_43, hA, hB, LA_28_43, hAA, A_loc_1_6_0, A_loc_1_6_1, A_loc_1_6_2, A_loc_1_6_3, A_loc_1_6_4, A_loc_1_6_5, A_loc_1_6_6, A_loc_1_6_7, A_loc_1_6_8, A_loc_1_6_9, A_loc_1_0_9, A_loc_1_1_9, A_loc_1_2_9, A_loc_1_3_9, A_loc_1_4_9, A_loc_1_5_9, A_loc_1_7_9, A_loc_1_8_9, A_loc_1_9_9, B_loc_1_6_9]
  dsimp only [qp_28_43, B557.pev, α, δ, d, b, k, e,
    fin8_val_0', fin8_val_1', fin8_val_2', fin8_val_3',
    fin8_val_4', fin8_val_5', fin8_val_6', fin8_val_7']
  push_cast
  ring


end CPhysUnit557DenseRows04Polynomial275
