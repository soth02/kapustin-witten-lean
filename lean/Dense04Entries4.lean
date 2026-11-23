import Dense04TableValues
import Dense04RawValues
import Dense04Operators

set_option autoImplicit false

open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal

namespace CPhysUnit557DenseRows04Polynomial275

@[simp] theorem fin8_val_0 : (0 : Fin 8).val = 0 := rfl
@[simp] theorem fin8_val_1 : (1 : Fin 8).val = 1 := rfl
@[simp] theorem fin8_val_2 : (2 : Fin 8).val = 2 := rfl
@[simp] theorem fin8_val_3 : (3 : Fin 8).val = 3 := rfl
@[simp] theorem fin8_val_4 : (4 : Fin 8).val = 4 := rfl
@[simp] theorem fin8_val_5 : (5 : Fin 8).val = 5 := rfl
@[simp] theorem fin8_val_6 : (6 : Fin 8).val = 6 := rfl
@[simp] theorem fin8_val_7 : (7 : Fin 8).val = 7 := rfl


set_option maxHeartbeats 600000 in
theorem entry_4_2 (z : ℝ) : Q z 4 2 = Pc z 4 2 := by
  have hA : A48 z 4 2 = A_loc z 2 1 0 := by
    rw [A48_eq_embed]
    exact (embed_row4_ite (A_loc z) 2).trans rfl
  have hB : B48 z 4 2 = B_loc z 2 1 0 := by
    rw [B48_eq_embed]
    exact (embed_row4_ite (B_loc z) 2).trans rfl
  have hAA : (A48 z * A48 z) 4 2 =
      A_loc z 2 1 0 * A_loc z 2 0 0 + A_loc z 2 1 1 * A_loc z 2 1 0 +
      A_loc z 2 1 2 * A_loc z 2 2 0 + A_loc z 2 1 3 * A_loc z 2 3 0 +
      A_loc z 2 1 4 * A_loc z 2 4 0 + A_loc z 2 1 5 * A_loc z 2 5 0 +
      A_loc z 2 1 6 * A_loc z 2 6 0 + A_loc z 2 1 7 * A_loc z 2 7 0 +
      A_loc z 2 1 8 * A_loc z 2 8 0 + A_loc z 2 1 9 * A_loc z 2 9 0 := by
    rw [A48_eq_embed]
    exact embed_mul_4_2 (A_loc z) (A_loc z)
  rw [Q_4_2, Pc_decomp, P_op_4_2, hA, hB, LA_4_2, hAA, A_loc_2_1_0, A_loc_2_1_1, A_loc_2_1_2, A_loc_2_1_3, A_loc_2_1_4, A_loc_2_1_5, A_loc_2_1_6, A_loc_2_1_7, A_loc_2_1_8, A_loc_2_1_9, A_loc_2_0_0, A_loc_2_2_0, A_loc_2_3_0, A_loc_2_4_0, A_loc_2_5_0, A_loc_2_6_0, A_loc_2_7_0, A_loc_2_8_0, A_loc_2_9_0, B_loc_2_1_0]
  dsimp only [qp_4_2, B557.pev, α, δ, d, b, k, e,
    fin8_val_0, fin8_val_1, fin8_val_2, fin8_val_3,
    fin8_val_4, fin8_val_5, fin8_val_6, fin8_val_7]
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem entry_4_4 (z : ℝ) : Q z 4 4 = Pc z 4 4 := by
  have hA : A48 z 4 4 = A_loc z 2 1 1 := by
    rw [A48_eq_embed]
    exact (embed_row4_ite (A_loc z) 4).trans rfl
  have hB : B48 z 4 4 = B_loc z 2 1 1 := by
    rw [B48_eq_embed]
    exact (embed_row4_ite (B_loc z) 4).trans rfl
  have hAA : (A48 z * A48 z) 4 4 =
      A_loc z 2 1 0 * A_loc z 2 0 1 + A_loc z 2 1 1 * A_loc z 2 1 1 +
      A_loc z 2 1 2 * A_loc z 2 2 1 + A_loc z 2 1 3 * A_loc z 2 3 1 +
      A_loc z 2 1 4 * A_loc z 2 4 1 + A_loc z 2 1 5 * A_loc z 2 5 1 +
      A_loc z 2 1 6 * A_loc z 2 6 1 + A_loc z 2 1 7 * A_loc z 2 7 1 +
      A_loc z 2 1 8 * A_loc z 2 8 1 + A_loc z 2 1 9 * A_loc z 2 9 1 := by
    rw [A48_eq_embed]
    exact embed_mul_4_4 (A_loc z) (A_loc z)
  rw [Q_4_4, Pc_decomp, P_op_4_4, hA, hB, LA_4_4, hAA, A_loc_2_1_0, A_loc_2_1_1, A_loc_2_1_2, A_loc_2_1_3, A_loc_2_1_4, A_loc_2_1_5, A_loc_2_1_6, A_loc_2_1_7, A_loc_2_1_8, A_loc_2_1_9, A_loc_2_0_1, A_loc_2_2_1, A_loc_2_3_1, A_loc_2_4_1, A_loc_2_5_1, A_loc_2_6_1, A_loc_2_7_1, A_loc_2_8_1, A_loc_2_9_1, B_loc_2_1_1]
  dsimp only [qp_4_4, B557.pev, α, δ, d, b, k, e,
    fin8_val_0, fin8_val_1, fin8_val_2, fin8_val_3,
    fin8_val_4, fin8_val_5, fin8_val_6, fin8_val_7]
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem entry_4_11 (z : ℝ) : Q z 4 11 = Pc z 4 11 := by
  have hA : A48 z 4 11 = A_loc z 2 1 2 := by
    rw [A48_eq_embed]
    exact (embed_row4_ite (A_loc z) 11).trans rfl
  have hB : B48 z 4 11 = B_loc z 2 1 2 := by
    rw [B48_eq_embed]
    exact (embed_row4_ite (B_loc z) 11).trans rfl
  have hAA : (A48 z * A48 z) 4 11 =
      A_loc z 2 1 0 * A_loc z 2 0 2 + A_loc z 2 1 1 * A_loc z 2 1 2 +
      A_loc z 2 1 2 * A_loc z 2 2 2 + A_loc z 2 1 3 * A_loc z 2 3 2 +
      A_loc z 2 1 4 * A_loc z 2 4 2 + A_loc z 2 1 5 * A_loc z 2 5 2 +
      A_loc z 2 1 6 * A_loc z 2 6 2 + A_loc z 2 1 7 * A_loc z 2 7 2 +
      A_loc z 2 1 8 * A_loc z 2 8 2 + A_loc z 2 1 9 * A_loc z 2 9 2 := by
    rw [A48_eq_embed]
    exact embed_mul_4_11 (A_loc z) (A_loc z)
  rw [Q_4_11, Pc_decomp, P_op_4_11, hA, hB, LA_4_11, hAA, A_loc_2_1_0, A_loc_2_1_1, A_loc_2_1_2, A_loc_2_1_3, A_loc_2_1_4, A_loc_2_1_5, A_loc_2_1_6, A_loc_2_1_7, A_loc_2_1_8, A_loc_2_1_9, A_loc_2_0_2, A_loc_2_2_2, A_loc_2_3_2, A_loc_2_4_2, A_loc_2_5_2, A_loc_2_6_2, A_loc_2_7_2, A_loc_2_8_2, A_loc_2_9_2, B_loc_2_1_2]
  dsimp only [qp_4_11, B557.pev, α, δ, d, b, k, e,
    fin8_val_0, fin8_val_1, fin8_val_2, fin8_val_3,
    fin8_val_4, fin8_val_5, fin8_val_6, fin8_val_7]
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem entry_4_12 (z : ℝ) : Q z 4 12 = Pc z 4 12 := by
  have hA : A48 z 4 12 = A_loc z 2 1 3 := by
    rw [A48_eq_embed]
    exact (embed_row4_ite (A_loc z) 12).trans rfl
  have hB : B48 z 4 12 = B_loc z 2 1 3 := by
    rw [B48_eq_embed]
    exact (embed_row4_ite (B_loc z) 12).trans rfl
  have hAA : (A48 z * A48 z) 4 12 =
      A_loc z 2 1 0 * A_loc z 2 0 3 + A_loc z 2 1 1 * A_loc z 2 1 3 +
      A_loc z 2 1 2 * A_loc z 2 2 3 + A_loc z 2 1 3 * A_loc z 2 3 3 +
      A_loc z 2 1 4 * A_loc z 2 4 3 + A_loc z 2 1 5 * A_loc z 2 5 3 +
      A_loc z 2 1 6 * A_loc z 2 6 3 + A_loc z 2 1 7 * A_loc z 2 7 3 +
      A_loc z 2 1 8 * A_loc z 2 8 3 + A_loc z 2 1 9 * A_loc z 2 9 3 := by
    rw [A48_eq_embed]
    exact embed_mul_4_12 (A_loc z) (A_loc z)
  rw [Q_4_12, Pc_decomp, P_op_4_12, hA, hB, LA_4_12, hAA, A_loc_2_1_0, A_loc_2_1_1, A_loc_2_1_2, A_loc_2_1_3, A_loc_2_1_4, A_loc_2_1_5, A_loc_2_1_6, A_loc_2_1_7, A_loc_2_1_8, A_loc_2_1_9, A_loc_2_0_3, A_loc_2_2_3, A_loc_2_3_3, A_loc_2_4_3, A_loc_2_5_3, A_loc_2_6_3, A_loc_2_7_3, A_loc_2_8_3, A_loc_2_9_3, B_loc_2_1_3]
  dsimp only [qp_4_12, B557.pev, α, δ, d, b, k, e,
    fin8_val_0, fin8_val_1, fin8_val_2, fin8_val_3,
    fin8_val_4, fin8_val_5, fin8_val_6, fin8_val_7]
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem entry_4_19 (z : ℝ) : Q z 4 19 = Pc z 4 19 := by
  have hA : A48 z 4 19 = A_loc z 2 1 4 := by
    rw [A48_eq_embed]
    exact (embed_row4_ite (A_loc z) 19).trans rfl
  have hB : B48 z 4 19 = B_loc z 2 1 4 := by
    rw [B48_eq_embed]
    exact (embed_row4_ite (B_loc z) 19).trans rfl
  have hAA : (A48 z * A48 z) 4 19 =
      A_loc z 2 1 0 * A_loc z 2 0 4 + A_loc z 2 1 1 * A_loc z 2 1 4 +
      A_loc z 2 1 2 * A_loc z 2 2 4 + A_loc z 2 1 3 * A_loc z 2 3 4 +
      A_loc z 2 1 4 * A_loc z 2 4 4 + A_loc z 2 1 5 * A_loc z 2 5 4 +
      A_loc z 2 1 6 * A_loc z 2 6 4 + A_loc z 2 1 7 * A_loc z 2 7 4 +
      A_loc z 2 1 8 * A_loc z 2 8 4 + A_loc z 2 1 9 * A_loc z 2 9 4 := by
    rw [A48_eq_embed]
    exact embed_mul_4_19 (A_loc z) (A_loc z)
  rw [Q_4_19, Pc_decomp, P_op_4_19, hA, hB, LA_4_19, hAA, A_loc_2_1_0, A_loc_2_1_1, A_loc_2_1_2, A_loc_2_1_3, A_loc_2_1_4, A_loc_2_1_5, A_loc_2_1_6, A_loc_2_1_7, A_loc_2_1_8, A_loc_2_1_9, A_loc_2_0_4, A_loc_2_2_4, A_loc_2_3_4, A_loc_2_4_4, A_loc_2_5_4, A_loc_2_6_4, A_loc_2_7_4, A_loc_2_8_4, A_loc_2_9_4, B_loc_2_1_4]
  dsimp only [qp_4_19, B557.pev, α, δ, d, b, k, e,
    fin8_val_0, fin8_val_1, fin8_val_2, fin8_val_3,
    fin8_val_4, fin8_val_5, fin8_val_6, fin8_val_7]
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem entry_4_25 (z : ℝ) : Q z 4 25 = Pc z 4 25 := by
  have hA : A48 z 4 25 = A_loc z 2 1 5 := by
    rw [A48_eq_embed]
    exact (embed_row4_ite (A_loc z) 25).trans rfl
  have hB : B48 z 4 25 = B_loc z 2 1 5 := by
    rw [B48_eq_embed]
    exact (embed_row4_ite (B_loc z) 25).trans rfl
  have hAA : (A48 z * A48 z) 4 25 =
      A_loc z 2 1 0 * A_loc z 2 0 5 + A_loc z 2 1 1 * A_loc z 2 1 5 +
      A_loc z 2 1 2 * A_loc z 2 2 5 + A_loc z 2 1 3 * A_loc z 2 3 5 +
      A_loc z 2 1 4 * A_loc z 2 4 5 + A_loc z 2 1 5 * A_loc z 2 5 5 +
      A_loc z 2 1 6 * A_loc z 2 6 5 + A_loc z 2 1 7 * A_loc z 2 7 5 +
      A_loc z 2 1 8 * A_loc z 2 8 5 + A_loc z 2 1 9 * A_loc z 2 9 5 := by
    rw [A48_eq_embed]
    exact embed_mul_4_25 (A_loc z) (A_loc z)
  rw [Q_4_25, Pc_decomp, P_op_4_25, hA, hB, LA_4_25, hAA, A_loc_2_1_0, A_loc_2_1_1, A_loc_2_1_2, A_loc_2_1_3, A_loc_2_1_4, A_loc_2_1_5, A_loc_2_1_6, A_loc_2_1_7, A_loc_2_1_8, A_loc_2_1_9, A_loc_2_0_5, A_loc_2_2_5, A_loc_2_3_5, A_loc_2_4_5, A_loc_2_5_5, A_loc_2_6_5, A_loc_2_7_5, A_loc_2_8_5, A_loc_2_9_5, B_loc_2_1_5]
  dsimp only [qp_4_25, B557.pev, α, δ, d, b, k, e,
    fin8_val_0, fin8_val_1, fin8_val_2, fin8_val_3,
    fin8_val_4, fin8_val_5, fin8_val_6, fin8_val_7]
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem entry_4_29 (z : ℝ) : Q z 4 29 = Pc z 4 29 := by
  have hA : A48 z 4 29 = A_loc z 2 1 6 := by
    rw [A48_eq_embed]
    exact (embed_row4_ite (A_loc z) 29).trans rfl
  have hB : B48 z 4 29 = B_loc z 2 1 6 := by
    rw [B48_eq_embed]
    exact (embed_row4_ite (B_loc z) 29).trans rfl
  have hAA : (A48 z * A48 z) 4 29 =
      A_loc z 2 1 0 * A_loc z 2 0 6 + A_loc z 2 1 1 * A_loc z 2 1 6 +
      A_loc z 2 1 2 * A_loc z 2 2 6 + A_loc z 2 1 3 * A_loc z 2 3 6 +
      A_loc z 2 1 4 * A_loc z 2 4 6 + A_loc z 2 1 5 * A_loc z 2 5 6 +
      A_loc z 2 1 6 * A_loc z 2 6 6 + A_loc z 2 1 7 * A_loc z 2 7 6 +
      A_loc z 2 1 8 * A_loc z 2 8 6 + A_loc z 2 1 9 * A_loc z 2 9 6 := by
    rw [A48_eq_embed]
    exact embed_mul_4_29 (A_loc z) (A_loc z)
  rw [Q_4_29, Pc_decomp, P_op_4_29, hA, hB, LA_4_29, hAA, A_loc_2_1_0, A_loc_2_1_1, A_loc_2_1_2, A_loc_2_1_3, A_loc_2_1_4, A_loc_2_1_5, A_loc_2_1_6, A_loc_2_1_7, A_loc_2_1_8, A_loc_2_1_9, A_loc_2_0_6, A_loc_2_2_6, A_loc_2_3_6, A_loc_2_4_6, A_loc_2_5_6, A_loc_2_6_6, A_loc_2_7_6, A_loc_2_8_6, A_loc_2_9_6, B_loc_2_1_6]
  dsimp only [qp_4_29, B557.pev, α, δ, d, b, k, e,
    fin8_val_0, fin8_val_1, fin8_val_2, fin8_val_3,
    fin8_val_4, fin8_val_5, fin8_val_6, fin8_val_7]
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem entry_4_34 (z : ℝ) : Q z 4 34 = Pc z 4 34 := by
  have hA : A48 z 4 34 = A_loc z 2 1 7 := by
    rw [A48_eq_embed]
    exact (embed_row4_ite (A_loc z) 34).trans rfl
  have hB : B48 z 4 34 = B_loc z 2 1 7 := by
    rw [B48_eq_embed]
    exact (embed_row4_ite (B_loc z) 34).trans rfl
  have hAA : (A48 z * A48 z) 4 34 =
      A_loc z 2 1 0 * A_loc z 2 0 7 + A_loc z 2 1 1 * A_loc z 2 1 7 +
      A_loc z 2 1 2 * A_loc z 2 2 7 + A_loc z 2 1 3 * A_loc z 2 3 7 +
      A_loc z 2 1 4 * A_loc z 2 4 7 + A_loc z 2 1 5 * A_loc z 2 5 7 +
      A_loc z 2 1 6 * A_loc z 2 6 7 + A_loc z 2 1 7 * A_loc z 2 7 7 +
      A_loc z 2 1 8 * A_loc z 2 8 7 + A_loc z 2 1 9 * A_loc z 2 9 7 := by
    rw [A48_eq_embed]
    exact embed_mul_4_34 (A_loc z) (A_loc z)
  rw [Q_4_34, Pc_decomp, P_op_4_34, hA, hB, LA_4_34, hAA, A_loc_2_1_0, A_loc_2_1_1, A_loc_2_1_2, A_loc_2_1_3, A_loc_2_1_4, A_loc_2_1_5, A_loc_2_1_6, A_loc_2_1_7, A_loc_2_1_8, A_loc_2_1_9, A_loc_2_0_7, A_loc_2_2_7, A_loc_2_3_7, A_loc_2_4_7, A_loc_2_5_7, A_loc_2_6_7, A_loc_2_7_7, A_loc_2_8_7, A_loc_2_9_7, B_loc_2_1_7]
  dsimp only [qp_4_34, B557.pev, α, δ, d, b, k, e,
    fin8_val_0, fin8_val_1, fin8_val_2, fin8_val_3,
    fin8_val_4, fin8_val_5, fin8_val_6, fin8_val_7]
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem entry_4_39 (z : ℝ) : Q z 4 39 = Pc z 4 39 := by
  have hA : A48 z 4 39 = A_loc z 2 1 8 := by
    rw [A48_eq_embed]
    exact (embed_row4_ite (A_loc z) 39).trans rfl
  have hB : B48 z 4 39 = B_loc z 2 1 8 := by
    rw [B48_eq_embed]
    exact (embed_row4_ite (B_loc z) 39).trans rfl
  have hAA : (A48 z * A48 z) 4 39 =
      A_loc z 2 1 0 * A_loc z 2 0 8 + A_loc z 2 1 1 * A_loc z 2 1 8 +
      A_loc z 2 1 2 * A_loc z 2 2 8 + A_loc z 2 1 3 * A_loc z 2 3 8 +
      A_loc z 2 1 4 * A_loc z 2 4 8 + A_loc z 2 1 5 * A_loc z 2 5 8 +
      A_loc z 2 1 6 * A_loc z 2 6 8 + A_loc z 2 1 7 * A_loc z 2 7 8 +
      A_loc z 2 1 8 * A_loc z 2 8 8 + A_loc z 2 1 9 * A_loc z 2 9 8 := by
    rw [A48_eq_embed]
    exact embed_mul_4_39 (A_loc z) (A_loc z)
  rw [Q_4_39, Pc_decomp, P_op_4_39, hA, hB, LA_4_39, hAA, A_loc_2_1_0, A_loc_2_1_1, A_loc_2_1_2, A_loc_2_1_3, A_loc_2_1_4, A_loc_2_1_5, A_loc_2_1_6, A_loc_2_1_7, A_loc_2_1_8, A_loc_2_1_9, A_loc_2_0_8, A_loc_2_2_8, A_loc_2_3_8, A_loc_2_4_8, A_loc_2_5_8, A_loc_2_6_8, A_loc_2_7_8, A_loc_2_8_8, A_loc_2_9_8, B_loc_2_1_8]
  dsimp only [qp_4_39, B557.pev, α, δ, d, b, k, e,
    fin8_val_0, fin8_val_1, fin8_val_2, fin8_val_3,
    fin8_val_4, fin8_val_5, fin8_val_6, fin8_val_7]
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem entry_4_44 (z : ℝ) : Q z 4 44 = Pc z 4 44 := by
  have hA : A48 z 4 44 = A_loc z 2 1 9 := by
    rw [A48_eq_embed]
    exact (embed_row4_ite (A_loc z) 44).trans rfl
  have hB : B48 z 4 44 = B_loc z 2 1 9 := by
    rw [B48_eq_embed]
    exact (embed_row4_ite (B_loc z) 44).trans rfl
  have hAA : (A48 z * A48 z) 4 44 =
      A_loc z 2 1 0 * A_loc z 2 0 9 + A_loc z 2 1 1 * A_loc z 2 1 9 +
      A_loc z 2 1 2 * A_loc z 2 2 9 + A_loc z 2 1 3 * A_loc z 2 3 9 +
      A_loc z 2 1 4 * A_loc z 2 4 9 + A_loc z 2 1 5 * A_loc z 2 5 9 +
      A_loc z 2 1 6 * A_loc z 2 6 9 + A_loc z 2 1 7 * A_loc z 2 7 9 +
      A_loc z 2 1 8 * A_loc z 2 8 9 + A_loc z 2 1 9 * A_loc z 2 9 9 := by
    rw [A48_eq_embed]
    exact embed_mul_4_44 (A_loc z) (A_loc z)
  rw [Q_4_44, Pc_decomp, P_op_4_44, hA, hB, LA_4_44, hAA, A_loc_2_1_0, A_loc_2_1_1, A_loc_2_1_2, A_loc_2_1_3, A_loc_2_1_4, A_loc_2_1_5, A_loc_2_1_6, A_loc_2_1_7, A_loc_2_1_8, A_loc_2_1_9, A_loc_2_0_9, A_loc_2_2_9, A_loc_2_3_9, A_loc_2_4_9, A_loc_2_5_9, A_loc_2_6_9, A_loc_2_7_9, A_loc_2_8_9, A_loc_2_9_9, B_loc_2_1_9]
  dsimp only [qp_4_44, B557.pev, α, δ, d, b, k, e,
    fin8_val_0, fin8_val_1, fin8_val_2, fin8_val_3,
    fin8_val_4, fin8_val_5, fin8_val_6, fin8_val_7]
  push_cast
  ring


end CPhysUnit557DenseRows04Polynomial275
