import CPhysFramePeriodicity057
import CPhysRodriguesExponential057
import CPhysFrameTranspose132
import CPhysOutputFrameCommutators134
set_option autoImplicit false
open KWCPhys363
open scoped Matrix
namespace CPhysHiggsFrameCovariance222

/-! Finite 8x8 slot commutators of the literal `j` with the literal signed `Kmat`s,
derived entrywise from the source rows (no supplied conclusion). -/

theorem j_K0_commutator_row0 (k : Fin 8) : (j * Kmat0 - Kmat0 * j) 0 k = (-Kmat1) 0 k := by
  fin_cases k <;> simp [Kmat0, Kmat1, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K0_commutator_row1 (k : Fin 8) : (j * Kmat0 - Kmat0 * j) 1 k = (-Kmat1) 1 k := by
  fin_cases k <;> simp [Kmat0, Kmat1, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K0_commutator_row2 (k : Fin 8) : (j * Kmat0 - Kmat0 * j) 2 k = (-Kmat1) 2 k := by
  fin_cases k <;> simp [Kmat0, Kmat1, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K0_commutator_row3 (k : Fin 8) : (j * Kmat0 - Kmat0 * j) 3 k = (-Kmat1) 3 k := by
  fin_cases k <;> simp [Kmat0, Kmat1, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K0_commutator_row4 (k : Fin 8) : (j * Kmat0 - Kmat0 * j) 4 k = (-Kmat1) 4 k := by
  fin_cases k <;> simp [Kmat0, Kmat1, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K0_commutator_row5 (k : Fin 8) : (j * Kmat0 - Kmat0 * j) 5 k = (-Kmat1) 5 k := by
  fin_cases k <;> simp [Kmat0, Kmat1, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K0_commutator_row6 (k : Fin 8) : (j * Kmat0 - Kmat0 * j) 6 k = (-Kmat1) 6 k := by
  fin_cases k <;> simp [Kmat0, Kmat1, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K0_commutator_row7 (k : Fin 8) : (j * Kmat0 - Kmat0 * j) 7 k = (-Kmat1) 7 k := by
  fin_cases k <;> simp [Kmat0, Kmat1, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K0_commutator : j * Kmat0 - Kmat0 * j = -Kmat1 := by
  ext i k
  fin_cases i
  · exact j_K0_commutator_row0 k
  · exact j_K0_commutator_row1 k
  · exact j_K0_commutator_row2 k
  · exact j_K0_commutator_row3 k
  · exact j_K0_commutator_row4 k
  · exact j_K0_commutator_row5 k
  · exact j_K0_commutator_row6 k
  · exact j_K0_commutator_row7 k

theorem j_K1_commutator_row0 (k : Fin 8) : (j * Kmat1 - Kmat1 * j) 0 k = (Kmat0) 0 k := by
  fin_cases k <;> simp [Kmat0, Kmat1, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K1_commutator_row1 (k : Fin 8) : (j * Kmat1 - Kmat1 * j) 1 k = (Kmat0) 1 k := by
  fin_cases k <;> simp [Kmat0, Kmat1, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K1_commutator_row2 (k : Fin 8) : (j * Kmat1 - Kmat1 * j) 2 k = (Kmat0) 2 k := by
  fin_cases k <;> simp [Kmat0, Kmat1, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K1_commutator_row3 (k : Fin 8) : (j * Kmat1 - Kmat1 * j) 3 k = (Kmat0) 3 k := by
  fin_cases k <;> simp [Kmat0, Kmat1, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K1_commutator_row4 (k : Fin 8) : (j * Kmat1 - Kmat1 * j) 4 k = (Kmat0) 4 k := by
  fin_cases k <;> simp [Kmat0, Kmat1, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K1_commutator_row5 (k : Fin 8) : (j * Kmat1 - Kmat1 * j) 5 k = (Kmat0) 5 k := by
  fin_cases k <;> simp [Kmat0, Kmat1, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K1_commutator_row6 (k : Fin 8) : (j * Kmat1 - Kmat1 * j) 6 k = (Kmat0) 6 k := by
  fin_cases k <;> simp [Kmat0, Kmat1, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K1_commutator_row7 (k : Fin 8) : (j * Kmat1 - Kmat1 * j) 7 k = (Kmat0) 7 k := by
  fin_cases k <;> simp [Kmat0, Kmat1, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K1_commutator : j * Kmat1 - Kmat1 * j = Kmat0 := by
  ext i k
  fin_cases i
  · exact j_K1_commutator_row0 k
  · exact j_K1_commutator_row1 k
  · exact j_K1_commutator_row2 k
  · exact j_K1_commutator_row3 k
  · exact j_K1_commutator_row4 k
  · exact j_K1_commutator_row5 k
  · exact j_K1_commutator_row6 k
  · exact j_K1_commutator_row7 k

theorem j_K2_commutator_row0 (k : Fin 8) : (j * Kmat2 - Kmat2 * j) 0 k = ((0 : Mat8)) 0 k := by
  fin_cases k <;> simp [Kmat2, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K2_commutator_row1 (k : Fin 8) : (j * Kmat2 - Kmat2 * j) 1 k = ((0 : Mat8)) 1 k := by
  fin_cases k <;> simp [Kmat2, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K2_commutator_row2 (k : Fin 8) : (j * Kmat2 - Kmat2 * j) 2 k = ((0 : Mat8)) 2 k := by
  fin_cases k <;> simp [Kmat2, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K2_commutator_row3 (k : Fin 8) : (j * Kmat2 - Kmat2 * j) 3 k = ((0 : Mat8)) 3 k := by
  fin_cases k <;> simp [Kmat2, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K2_commutator_row4 (k : Fin 8) : (j * Kmat2 - Kmat2 * j) 4 k = ((0 : Mat8)) 4 k := by
  fin_cases k <;> simp [Kmat2, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K2_commutator_row5 (k : Fin 8) : (j * Kmat2 - Kmat2 * j) 5 k = ((0 : Mat8)) 5 k := by
  fin_cases k <;> simp [Kmat2, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K2_commutator_row6 (k : Fin 8) : (j * Kmat2 - Kmat2 * j) 6 k = ((0 : Mat8)) 6 k := by
  fin_cases k <;> simp [Kmat2, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K2_commutator_row7 (k : Fin 8) : (j * Kmat2 - Kmat2 * j) 7 k = ((0 : Mat8)) 7 k := by
  fin_cases k <;> simp [Kmat2, signedMatrix, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Fin.sum_univ_eight,
    Matrix.cons_val_zero', Matrix.cons_val_succ', KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2, KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5, KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7, KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1, KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3, KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5, KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7, KWCPhysFrame007.j_entry2_0, KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry2_2, KWCPhysFrame007.j_entry2_3, KWCPhysFrame007.j_entry2_4, KWCPhysFrame007.j_entry2_5, KWCPhysFrame007.j_entry2_6, KWCPhysFrame007.j_entry2_7, KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7, KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2, KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5, KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7, KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7, KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7, KWCPhysFrame007.j_entry7_0, KWCPhysFrame007.j_entry7_1, KWCPhysFrame007.j_entry7_2, KWCPhysFrame007.j_entry7_3, KWCPhysFrame007.j_entry7_4, KWCPhysFrame007.j_entry7_5, KWCPhysFrame007.j_entry7_6, KWCPhysFrame007.j_entry7_7]

theorem j_K2_commutator : j * Kmat2 - Kmat2 * j = (0 : Mat8) := by
  ext i k
  fin_cases i
  · exact j_K2_commutator_row0 k
  · exact j_K2_commutator_row1 k
  · exact j_K2_commutator_row2 k
  · exact j_K2_commutator_row3 k
  · exact j_K2_commutator_row4 k
  · exact j_K2_commutator_row5 k
  · exact j_K2_commutator_row6 k
  · exact j_K2_commutator_row7 k

/-- Finite 3x3 fibre commutators of the literal `adT` with `adXf`, `adYf`. -/
theorem adT_adXf_commutator : adT * adXf - adXf * adT = adYf := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.sub_apply, Matrix.cons_val_zero', Matrix.cons_val_succ']

theorem adT_adYf_commutator : adT * adYf - adYf * adT = -adXf := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.cons_val_zero', Matrix.cons_val_succ']

/-- Commutator of the literal generator `G` with one Kronecker block. -/
theorem G_kr_commutator (K : Mat8) (D : Mat3) :
    G * kr K D - kr K D * G = kr (j * K - K * j) D + kr K (adT * D - D * adT) := by
  rw [G, L, add_mul, mul_add, KWCPhysFrame007.kr_mul, KWCPhysFrame007.kr_mul,
    KWCPhysFrame007.kr_mul, KWCPhysFrame007.kr_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]
  ext i k
  simp only [kr, Matrix.add_apply, Matrix.sub_apply]
  ring

theorem G_Tx_commutator :
    G * (kr Kmat0 adXf + kr Kmat1 adYf) - (kr Kmat0 adXf + kr Kmat1 adYf) * G =
      (2 : ℝ) • (kr Kmat0 adYf - kr Kmat1 adXf) := by
  have e : G * (kr Kmat0 adXf + kr Kmat1 adYf) - (kr Kmat0 adXf + kr Kmat1 adYf) * G =
      (G * kr Kmat0 adXf - kr Kmat0 adXf * G) + (G * kr Kmat1 adYf - kr Kmat1 adYf * G) := by
    rw [mul_add, add_mul]; abel
  rw [e, G_kr_commutator, G_kr_commutator, j_K0_commutator, j_K1_commutator,
    adT_adXf_commutator, adT_adYf_commutator]
  ext i k
  simp only [kr, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

theorem G_Ty_commutator :
    G * (kr Kmat0 adYf - kr Kmat1 adXf) - (kr Kmat0 adYf - kr Kmat1 adXf) * G =
      -((2 : ℝ) • (kr Kmat0 adXf + kr Kmat1 adYf)) := by
  have e : G * (kr Kmat0 adYf - kr Kmat1 adXf) - (kr Kmat0 adYf - kr Kmat1 adXf) * G =
      (G * kr Kmat0 adYf - kr Kmat0 adYf * G) - (G * kr Kmat1 adXf - kr Kmat1 adXf * G) := by
    rw [mul_sub, sub_mul]; abel
  rw [e, G_kr_commutator, G_kr_commutator, j_K0_commutator, j_K1_commutator,
    adT_adXf_commutator, adT_adYf_commutator]
  ext i k
  simp only [kr, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

theorem G_Tt_commute : G * kr Kmat2 adT = kr Kmat2 adT * G := by
  have e := G_kr_commutator Kmat2 adT
  rw [j_K2_commutator, sub_self] at e
  have h0 : kr (0 : Mat8) adT + kr Kmat2 (0 : Mat3) = 0 := by
    ext i k
    simp [kr]
  rw [h0] at e
  exact sub_eq_zero.mp e

/-- Doubled-angle conjugation from the two commutator relations: an exact
constant-of-motion argument, valid for every real `t`. -/
theorem exp_conj_rot (A B : Mat24)
    (hA : G * A - A * G = (2 : ℝ) • B) (hB : G * B - B * G = -((2 : ℝ) • A)) (t : ℝ) :
    NormedSpace.exp ℝ (t • G) * A * NormedSpace.exp ℝ ((-t) • G) =
      Real.cos (2 * t) • A + Real.sin (2 * t) • B := by
  letI : SeminormedRing Mat24 := Matrix.linftyOpSemiNormedRing
  letI : NormedRing Mat24 := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ Mat24 := Matrix.linftyOpNormedAlgebra
  let W : ℝ → Mat24 := fun u => Real.cos (2 * u) • A + Real.sin (2 * u) • B
  let W' : ℝ → Mat24 := fun u => (-(Real.sin (2 * u) * 2)) • A + (Real.cos (2 * u) * 2) • B
  have hW (u : ℝ) : HasDerivAt W (W' u) u := by
    have h2 : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have hc := (h2.cos).smul_const A
    have hs := (h2.sin).smul_const B
    have := hc.add hs
    convert this using 1
    simp only [W']
    ring_nf
  have hcomm (u : ℝ) : G * W u - W u * G =
      Real.cos (2 * u) • ((2 : ℝ) • B) + Real.sin (2 * u) • (-((2 : ℝ) • A)) := by
    rw [← hA, ← hB]
    simp only [W, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  have hzero (u : ℝ) : W' u - (G * W u - W u * G) = 0 := by
    rw [hcomm]
    simp only [W', smul_neg, smul_smul, add_smul, neg_smul]
    module
  let Q : ℝ → Mat24 := fun u =>
    NormedSpace.exp ℝ (u • (-G)) * W u * NormedSpace.exp ℝ (u • G)
  have hQ (u : ℝ) : HasDerivAt Q 0 u := by
    have hE1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-G) u
    have hE2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) G u
    have hd := (hE1.mul (hW u)).mul hE2
    convert hd using 1
    have e : NormedSpace.exp ℝ (u • -G) * -G * W u * NormedSpace.exp ℝ (u • G) +
        NormedSpace.exp ℝ (u • -G) * W' u * NormedSpace.exp ℝ (u • G) +
        NormedSpace.exp ℝ (u • -G) * W u * (G * NormedSpace.exp ℝ (u • G)) =
        NormedSpace.exp ℝ (u • -G) * (W' u - (G * W u - W u * G)) *
          NormedSpace.exp ℝ (u • G) := by
      simp only [mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]
      abel
    symm
    rw [add_mul, e, hzero, mul_zero, zero_mul]
  have hconst : Q t = Q 0 :=
    is_const_of_deriv_eq_zero (fun u => (hQ u).differentiableAt) (fun u => (hQ u).deriv) t 0
  have hQ0 : Q 0 = A := by
    simp [Q, W, NormedSpace.exp_zero]
  have hinv1 : NormedSpace.exp ℝ (t • G) * NormedSpace.exp ℝ (t • (-G)) = 1 := by
    have hc : Commute (t • G) (t • (-G)) :=
      (((Commute.refl G).neg_right).smul_left t).smul_right t
    rw [← NormedSpace.exp_add_of_commute hc, ← smul_add, add_neg_cancel, smul_zero,
      NormedSpace.exp_zero]
  have hinv2 : NormedSpace.exp ℝ (t • (-G)) * NormedSpace.exp ℝ (t • G) = 1 := by
    have hc : Commute (t • (-G)) (t • G) :=
      (((Commute.refl G).neg_left).smul_left t).smul_right t
    rw [← NormedSpace.exp_add_of_commute hc, ← smul_add, neg_add_cancel, smul_zero,
      NormedSpace.exp_zero]
  have hQt : NormedSpace.exp ℝ (t • (-G)) * W t * NormedSpace.exp ℝ (t • G) = A := by
    rw [← hQ0]; exact hconst
  have hneg : (-t) • G = t • (-G) := by rw [neg_smul, smul_neg]
  rw [hneg]
  conv_lhs => rw [← hQt]
  calc NormedSpace.exp ℝ (t • G) *
        (NormedSpace.exp ℝ (t • (-G)) * W t * NormedSpace.exp ℝ (t • G)) *
        NormedSpace.exp ℝ (t • (-G))
      = (NormedSpace.exp ℝ (t • G) * NormedSpace.exp ℝ (t • (-G))) * W t *
        (NormedSpace.exp ℝ (t • G) * NormedSpace.exp ℝ (t • (-G))) := by
        simp only [mul_assoc]
    _ = W t := by rw [hinv1, one_mul, mul_one]

theorem exp_conj_fixed (T : Mat24) (hT : G * T = T * G) (t : ℝ) :
    NormedSpace.exp ℝ (t • G) * T * NormedSpace.exp ℝ ((-t) • G) = T := by
  letI : SeminormedRing Mat24 := Matrix.linftyOpSemiNormedRing
  letI : NormedRing Mat24 := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ Mat24 := Matrix.linftyOpNormedAlgebra
  have hc : Commute (t • G) T := (show Commute G T from hT).smul_left t
  have hE : Commute (NormedSpace.exp ℝ (t • G)) T := hc.exp_left (𝕂 := ℝ)
  have hinv : NormedSpace.exp ℝ (t • G) * NormedSpace.exp ℝ ((-t) • G) = 1 := by
    have hc2 : Commute (t • G) ((-t) • G) :=
      ((Commute.refl G).smul_left t).smul_right (-t)
    rw [← NormedSpace.exp_add_of_commute hc2, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  rw [hE.eq, mul_assoc, hinv, mul_one]

theorem literal_higgs_frame_covariance
    (h φ : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf;
    let Ty : Mat24 := kr Kmat0 adYf - kr Kmat1 adXf;
    let Tt : Mat24 := kr Kmat2 adT;
    U φ * V0 h * Uinv φ =
      (p h / (h * q h)) •
        (Real.cos (2 * φ) • Tx + Real.sin (2 * φ) • Ty) +
      ((1 + 3 * h ^ 2) / (h * q h)) • Tt := by
  intro Tx Ty Tt
  have hUinv : Uinv φ = NormedSpace.exp ℝ ((-φ) • G) := by
    rw [CPhysFrameTranspose132.Uinv_eq_transpose, CPhysFrameTranspose132.U_transpose, U]
  have hV : V0 h = (p h / (h * q h)) • Tx + ((1 + 3 * h ^ 2) / (h * q h)) • Tt := rfl
  rw [hUinv, hV, U, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, exp_conj_rot Tx Ty G_Tx_commutator G_Ty_commutator φ,
    exp_conj_fixed Tt G_Tt_commute φ]

end CPhysHiggsFrameCovariance222
