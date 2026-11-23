import CPhysLow074Mode3Rows18_19Algebra240
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows18_19Clearing240
theorem j_literal : KWCPhys363.j = ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, (-1), 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, (-1), 0, 0, 0, 0, 0]] := by
  ext i c
  fin_cases i <;> fin_cases c
  · exact j_entry0_0
  · exact j_entry0_1
  · exact j_entry0_2
  · exact j_entry0_3
  · exact j_entry0_4
  · exact j_entry0_5
  · exact j_entry0_6
  · exact j_entry0_7
  · exact j_entry1_0
  · exact j_entry1_1
  · exact j_entry1_2
  · exact j_entry1_3
  · exact j_entry1_4
  · exact j_entry1_5
  · exact j_entry1_6
  · exact j_entry1_7
  · exact j_entry2_0
  · exact j_entry2_1
  · exact j_entry2_2
  · exact j_entry2_3
  · exact j_entry2_4
  · exact j_entry2_5
  · exact j_entry2_6
  · exact j_entry2_7
  · exact j_entry3_0
  · exact j_entry3_1
  · exact j_entry3_2
  · exact j_entry3_3
  · exact j_entry3_4
  · exact j_entry3_5
  · exact j_entry3_6
  · exact j_entry3_7
  · exact j_entry4_0
  · exact j_entry4_1
  · exact j_entry4_2
  · exact j_entry4_3
  · exact j_entry4_4
  · exact j_entry4_5
  · exact j_entry4_6
  · exact j_entry4_7
  · exact j_entry5_0
  · exact j_entry5_1
  · exact j_entry5_2
  · exact j_entry5_3
  · exact j_entry5_4
  · exact j_entry5_5
  · exact j_entry5_6
  · exact j_entry5_7
  · exact j_entry6_0
  · exact j_entry6_1
  · exact j_entry6_2
  · exact j_entry6_3
  · exact j_entry6_4
  · exact j_entry6_5
  · exact j_entry6_6
  · exact j_entry6_7
  · exact j_entry7_0
  · exact j_entry7_1
  · exact j_entry7_2
  · exact j_entry7_3
  · exact j_entry7_4
  · exact j_entry7_5
  · exact j_entry7_6
  · exact j_entry7_7
theorem G_18_0 : (G) 18 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_1 : (G) 18 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_2 : (G) 18 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_3 : (G) 18 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_4 : (G) 18 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_5 : (G) 18 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_6 : (G) 18 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_7 : (G) 18 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_8 : (G) 18 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_9 : (G) 18 9 = 1 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_10 : (G) 18 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_11 : (G) 18 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_12 : (G) 18 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_13 : (G) 18 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_14 : (G) 18 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_15 : (G) 18 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_16 : (G) 18 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_17 : (G) 18 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_18 : (G) 18 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_19 : (G) 18 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_20 : (G) 18 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_21 : (G) 18 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_22 : (G) 18 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_18_23 : (G) 18 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_row_18 (c : Fin 24) : (G) 18 c = if c = 9 then 1 else 0 := by
  fin_cases c
  · simpa using G_18_0
  · simpa using G_18_1
  · simpa using G_18_2
  · simpa using G_18_3
  · simpa using G_18_4
  · simpa using G_18_5
  · simpa using G_18_6
  · simpa using G_18_7
  · simpa using G_18_8
  · simpa using G_18_9
  · simpa using G_18_10
  · simpa using G_18_11
  · simpa using G_18_12
  · simpa using G_18_13
  · simpa using G_18_14
  · simpa using G_18_15
  · simpa using G_18_16
  · simpa using G_18_17
  · simpa using G_18_18
  · simpa using G_18_19
  · simpa using G_18_20
  · simpa using G_18_21
  · simpa using G_18_22
  · simpa using G_18_23
theorem G_19_0 : (G) 19 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_1 : (G) 19 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_2 : (G) 19 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_3 : (G) 19 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_4 : (G) 19 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_5 : (G) 19 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_6 : (G) 19 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_7 : (G) 19 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_8 : (G) 19 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_9 : (G) 19 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_10 : (G) 19 10 = 1 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_11 : (G) 19 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_12 : (G) 19 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_13 : (G) 19 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_14 : (G) 19 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_15 : (G) 19 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_16 : (G) 19 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_17 : (G) 19 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_18 : (G) 19 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_19 : (G) 19 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_20 : (G) 19 20 = (-1) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_21 : (G) 19 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_22 : (G) 19 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_19_23 : (G) 19 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_row_19 (c : Fin 24) : (G) 19 c = if c = 10 then 1 else if c = 20 then (-1) else 0 := by
  fin_cases c
  · simpa using G_19_0
  · simpa using G_19_1
  · simpa using G_19_2
  · simpa using G_19_3
  · simpa using G_19_4
  · simpa using G_19_5
  · simpa using G_19_6
  · simpa using G_19_7
  · simpa using G_19_8
  · simpa using G_19_9
  · simpa using G_19_10
  · simpa using G_19_11
  · simpa using G_19_12
  · simpa using G_19_13
  · simpa using G_19_14
  · simpa using G_19_15
  · simpa using G_19_16
  · simpa using G_19_17
  · simpa using G_19_18
  · simpa using G_19_19
  · simpa using G_19_20
  · simpa using G_19_21
  · simpa using G_19_22
  · simpa using G_19_23
theorem L_18_0 : (L) 18 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_1 : (L) 18 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_2 : (L) 18 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_3 : (L) 18 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_4 : (L) 18 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_5 : (L) 18 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_6 : (L) 18 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_7 : (L) 18 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_8 : (L) 18 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_9 : (L) 18 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_10 : (L) 18 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_11 : (L) 18 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_12 : (L) 18 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_13 : (L) 18 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_14 : (L) 18 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_15 : (L) 18 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_16 : (L) 18 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_17 : (L) 18 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_18 : (L) 18 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_19 : (L) 18 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_20 : (L) 18 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_21 : (L) 18 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_22 : (L) 18 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_18_23 : (L) 18 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_row_18 (c : Fin 24) : (L) 18 c = 0 := by
  fin_cases c
  · simpa using L_18_0
  · simpa using L_18_1
  · simpa using L_18_2
  · simpa using L_18_3
  · simpa using L_18_4
  · simpa using L_18_5
  · simpa using L_18_6
  · simpa using L_18_7
  · simpa using L_18_8
  · simpa using L_18_9
  · simpa using L_18_10
  · simpa using L_18_11
  · simpa using L_18_12
  · simpa using L_18_13
  · simpa using L_18_14
  · simpa using L_18_15
  · simpa using L_18_16
  · simpa using L_18_17
  · simpa using L_18_18
  · simpa using L_18_19
  · simpa using L_18_20
  · simpa using L_18_21
  · simpa using L_18_22
  · simpa using L_18_23
theorem L_19_0 : (L) 19 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_1 : (L) 19 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_2 : (L) 19 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_3 : (L) 19 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_4 : (L) 19 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_5 : (L) 19 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_6 : (L) 19 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_7 : (L) 19 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_8 : (L) 19 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_9 : (L) 19 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_10 : (L) 19 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_11 : (L) 19 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_12 : (L) 19 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_13 : (L) 19 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_14 : (L) 19 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_15 : (L) 19 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_16 : (L) 19 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_17 : (L) 19 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_18 : (L) 19 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_19 : (L) 19 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_20 : (L) 19 20 = (-1) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_21 : (L) 19 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_22 : (L) 19 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_19_23 : (L) 19 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_row_19 (c : Fin 24) : (L) 19 c = if c = 20 then (-1) else 0 := by
  fin_cases c
  · simpa using L_19_0
  · simpa using L_19_1
  · simpa using L_19_2
  · simpa using L_19_3
  · simpa using L_19_4
  · simpa using L_19_5
  · simpa using L_19_6
  · simpa using L_19_7
  · simpa using L_19_8
  · simpa using L_19_9
  · simpa using L_19_10
  · simpa using L_19_11
  · simpa using L_19_12
  · simpa using L_19_13
  · simpa using L_19_14
  · simpa using L_19_15
  · simpa using L_19_16
  · simpa using L_19_17
  · simpa using L_19_18
  · simpa using L_19_19
  · simpa using L_19_20
  · simpa using L_19_21
  · simpa using L_19_22
  · simpa using L_19_23
theorem GG_18_0 : (G * G) 18 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_1 : (G * G) 18 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_2 : (G * G) 18 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_3 : (G * G) 18 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_4 : (G * G) 18 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_5 : (G * G) 18 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_6 : (G * G) 18 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_7 : (G * G) 18 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_8 : (G * G) 18 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_9 : (G * G) 18 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_10 : (G * G) 18 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_11 : (G * G) 18 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_12 : (G * G) 18 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_13 : (G * G) 18 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_14 : (G * G) 18 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_15 : (G * G) 18 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_16 : (G * G) 18 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_17 : (G * G) 18 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_18 : (G * G) 18 18 = (-1) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_19 : (G * G) 18 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_20 : (G * G) 18 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_21 : (G * G) 18 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_22 : (G * G) 18 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_18_23 : (G * G) 18 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_row_18 (c : Fin 24) : (G * G) 18 c = if c = 18 then (-1) else 0 := by
  fin_cases c
  · simpa using GG_18_0
  · simpa using GG_18_1
  · simpa using GG_18_2
  · simpa using GG_18_3
  · simpa using GG_18_4
  · simpa using GG_18_5
  · simpa using GG_18_6
  · simpa using GG_18_7
  · simpa using GG_18_8
  · simpa using GG_18_9
  · simpa using GG_18_10
  · simpa using GG_18_11
  · simpa using GG_18_12
  · simpa using GG_18_13
  · simpa using GG_18_14
  · simpa using GG_18_15
  · simpa using GG_18_16
  · simpa using GG_18_17
  · simpa using GG_18_18
  · simpa using GG_18_19
  · simpa using GG_18_20
  · simpa using GG_18_21
  · simpa using GG_18_22
  · simpa using GG_18_23
theorem GG_19_0 : (G * G) 19 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_1 : (G * G) 19 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_2 : (G * G) 19 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_3 : (G * G) 19 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_4 : (G * G) 19 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_5 : (G * G) 19 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_6 : (G * G) 19 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_7 : (G * G) 19 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_8 : (G * G) 19 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_9 : (G * G) 19 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_10 : (G * G) 19 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_11 : (G * G) 19 11 = (-2) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_12 : (G * G) 19 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_13 : (G * G) 19 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_14 : (G * G) 19 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_15 : (G * G) 19 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_16 : (G * G) 19 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_17 : (G * G) 19 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_18 : (G * G) 19 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_19 : (G * G) 19 19 = (-2) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_20 : (G * G) 19 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_21 : (G * G) 19 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_22 : (G * G) 19 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_19_23 : (G * G) 19 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_row_19 (c : Fin 24) : (G * G) 19 c = if c = 11 then (-2) else if c = 19 then (-2) else 0 := by
  fin_cases c
  · simpa using GG_19_0
  · simpa using GG_19_1
  · simpa using GG_19_2
  · simpa using GG_19_3
  · simpa using GG_19_4
  · simpa using GG_19_5
  · simpa using GG_19_6
  · simpa using GG_19_7
  · simpa using GG_19_8
  · simpa using GG_19_9
  · simpa using GG_19_10
  · simpa using GG_19_11
  · simpa using GG_19_12
  · simpa using GG_19_13
  · simpa using GG_19_14
  · simpa using GG_19_15
  · simpa using GG_19_16
  · simpa using GG_19_17
  · simpa using GG_19_18
  · simpa using GG_19_19
  · simpa using GG_19_20
  · simpa using GG_19_21
  · simpa using GG_19_22
  · simpa using GG_19_23
theorem GL_18_0 : (G * L) 18 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_1 : (G * L) 18 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_2 : (G * L) 18 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_3 : (G * L) 18 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_4 : (G * L) 18 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_5 : (G * L) 18 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_6 : (G * L) 18 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_7 : (G * L) 18 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_8 : (G * L) 18 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_9 : (G * L) 18 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_10 : (G * L) 18 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_11 : (G * L) 18 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_12 : (G * L) 18 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_13 : (G * L) 18 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_14 : (G * L) 18 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_15 : (G * L) 18 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_16 : (G * L) 18 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_17 : (G * L) 18 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_18 : (G * L) 18 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_19 : (G * L) 18 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_20 : (G * L) 18 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_21 : (G * L) 18 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_22 : (G * L) 18 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_18_23 : (G * L) 18 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_row_18 (c : Fin 24) : (G * L) 18 c = 0 := by
  fin_cases c
  · simpa using GL_18_0
  · simpa using GL_18_1
  · simpa using GL_18_2
  · simpa using GL_18_3
  · simpa using GL_18_4
  · simpa using GL_18_5
  · simpa using GL_18_6
  · simpa using GL_18_7
  · simpa using GL_18_8
  · simpa using GL_18_9
  · simpa using GL_18_10
  · simpa using GL_18_11
  · simpa using GL_18_12
  · simpa using GL_18_13
  · simpa using GL_18_14
  · simpa using GL_18_15
  · simpa using GL_18_16
  · simpa using GL_18_17
  · simpa using GL_18_18
  · simpa using GL_18_19
  · simpa using GL_18_20
  · simpa using GL_18_21
  · simpa using GL_18_22
  · simpa using GL_18_23
theorem GL_19_0 : (G * L) 19 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_1 : (G * L) 19 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_2 : (G * L) 19 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_3 : (G * L) 19 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_4 : (G * L) 19 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_5 : (G * L) 19 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_6 : (G * L) 19 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_7 : (G * L) 19 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_8 : (G * L) 19 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_9 : (G * L) 19 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_10 : (G * L) 19 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_11 : (G * L) 19 11 = (-1) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_12 : (G * L) 19 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_13 : (G * L) 19 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_14 : (G * L) 19 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_15 : (G * L) 19 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_16 : (G * L) 19 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_17 : (G * L) 19 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_18 : (G * L) 19 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_19 : (G * L) 19 19 = (-1) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_20 : (G * L) 19 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_21 : (G * L) 19 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_22 : (G * L) 19 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_19_23 : (G * L) 19 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_row_19 (c : Fin 24) : (G * L) 19 c = if c = 11 then (-1) else if c = 19 then (-1) else 0 := by
  fin_cases c
  · simpa using GL_19_0
  · simpa using GL_19_1
  · simpa using GL_19_2
  · simpa using GL_19_3
  · simpa using GL_19_4
  · simpa using GL_19_5
  · simpa using GL_19_6
  · simpa using GL_19_7
  · simpa using GL_19_8
  · simpa using GL_19_9
  · simpa using GL_19_10
  · simpa using GL_19_11
  · simpa using GL_19_12
  · simpa using GL_19_13
  · simpa using GL_19_14
  · simpa using GL_19_15
  · simpa using GL_19_16
  · simpa using GL_19_17
  · simpa using GL_19_18
  · simpa using GL_19_19
  · simpa using GL_19_20
  · simpa using GL_19_21
  · simpa using GL_19_22
  · simpa using GL_19_23
theorem LL_18_0 : (L * L) 18 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_1 : (L * L) 18 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_2 : (L * L) 18 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_3 : (L * L) 18 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_4 : (L * L) 18 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_5 : (L * L) 18 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_6 : (L * L) 18 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_7 : (L * L) 18 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_8 : (L * L) 18 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_9 : (L * L) 18 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_10 : (L * L) 18 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_11 : (L * L) 18 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_12 : (L * L) 18 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_13 : (L * L) 18 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_14 : (L * L) 18 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_15 : (L * L) 18 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_16 : (L * L) 18 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_17 : (L * L) 18 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_18 : (L * L) 18 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_19 : (L * L) 18 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_20 : (L * L) 18 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_21 : (L * L) 18 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_22 : (L * L) 18 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_18_23 : (L * L) 18 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_row_18 (c : Fin 24) : (L * L) 18 c = 0 := by
  fin_cases c
  · simpa using LL_18_0
  · simpa using LL_18_1
  · simpa using LL_18_2
  · simpa using LL_18_3
  · simpa using LL_18_4
  · simpa using LL_18_5
  · simpa using LL_18_6
  · simpa using LL_18_7
  · simpa using LL_18_8
  · simpa using LL_18_9
  · simpa using LL_18_10
  · simpa using LL_18_11
  · simpa using LL_18_12
  · simpa using LL_18_13
  · simpa using LL_18_14
  · simpa using LL_18_15
  · simpa using LL_18_16
  · simpa using LL_18_17
  · simpa using LL_18_18
  · simpa using LL_18_19
  · simpa using LL_18_20
  · simpa using LL_18_21
  · simpa using LL_18_22
  · simpa using LL_18_23
theorem LL_19_0 : (L * L) 19 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_1 : (L * L) 19 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_2 : (L * L) 19 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_3 : (L * L) 19 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_4 : (L * L) 19 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_5 : (L * L) 19 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_6 : (L * L) 19 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_7 : (L * L) 19 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_8 : (L * L) 19 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_9 : (L * L) 19 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_10 : (L * L) 19 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_11 : (L * L) 19 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_12 : (L * L) 19 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_13 : (L * L) 19 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_14 : (L * L) 19 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_15 : (L * L) 19 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_16 : (L * L) 19 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_17 : (L * L) 19 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_18 : (L * L) 19 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_19 : (L * L) 19 19 = (-1) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_20 : (L * L) 19 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_21 : (L * L) 19 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_22 : (L * L) 19 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_19_23 : (L * L) 19 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_row_19 (c : Fin 24) : (L * L) 19 c = if c = 19 then (-1) else 0 := by
  fin_cases c
  · simpa using LL_19_0
  · simpa using LL_19_1
  · simpa using LL_19_2
  · simpa using LL_19_3
  · simpa using LL_19_4
  · simpa using LL_19_5
  · simpa using LL_19_6
  · simpa using LL_19_7
  · simpa using LL_19_8
  · simpa using LL_19_9
  · simpa using LL_19_10
  · simpa using LL_19_11
  · simpa using LL_19_12
  · simpa using LL_19_13
  · simpa using LL_19_14
  · simpa using LL_19_15
  · simpa using LL_19_16
  · simpa using LL_19_17
  · simpa using LL_19_18
  · simpa using LL_19_19
  · simpa using LL_19_20
  · simpa using LL_19_21
  · simpa using LL_19_22
  · simpa using LL_19_23
theorem C4_18_0 : (C4) 18 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_1 : (C4) 18 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_2 : (C4) 18 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_3 : (C4) 18 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_4 : (C4) 18 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_5 : (C4) 18 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_6 : (C4) 18 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_7 : (C4) 18 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_8 : (C4) 18 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_9 : (C4) 18 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_10 : (C4) 18 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_11 : (C4) 18 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_12 : (C4) 18 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_13 : (C4) 18 13 = 2 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_14 : (C4) 18 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_15 : (C4) 18 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_16 : (C4) 18 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_17 : (C4) 18 17 = 2 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_18 : (C4) 18 18 = 2 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_19 : (C4) 18 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_20 : (C4) 18 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_21 : (C4) 18 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_22 : (C4) 18 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_18_23 : (C4) 18 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_row_18 (c : Fin 24) : (C4) 18 c = if c = 13 then 2 else if c = 17 then 2 else if c = 18 then 2 else 0 := by
  fin_cases c
  · simpa using C4_18_0
  · simpa using C4_18_1
  · simpa using C4_18_2
  · simpa using C4_18_3
  · simpa using C4_18_4
  · simpa using C4_18_5
  · simpa using C4_18_6
  · simpa using C4_18_7
  · simpa using C4_18_8
  · simpa using C4_18_9
  · simpa using C4_18_10
  · simpa using C4_18_11
  · simpa using C4_18_12
  · simpa using C4_18_13
  · simpa using C4_18_14
  · simpa using C4_18_15
  · simpa using C4_18_16
  · simpa using C4_18_17
  · simpa using C4_18_18
  · simpa using C4_18_19
  · simpa using C4_18_20
  · simpa using C4_18_21
  · simpa using C4_18_22
  · simpa using C4_18_23
theorem C4_19_0 : (C4) 19 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_1 : (C4) 19 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_2 : (C4) 19 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_3 : (C4) 19 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_4 : (C4) 19 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_5 : (C4) 19 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_6 : (C4) 19 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_7 : (C4) 19 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_8 : (C4) 19 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_9 : (C4) 19 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_10 : (C4) 19 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_11 : (C4) 19 11 = 2 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_12 : (C4) 19 12 = (-2) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_13 : (C4) 19 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_14 : (C4) 19 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_15 : (C4) 19 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_16 : (C4) 19 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_17 : (C4) 19 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_18 : (C4) 19 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_19 : (C4) 19 19 = 2 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_20 : (C4) 19 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_21 : (C4) 19 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_22 : (C4) 19 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_19_23 : (C4) 19 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_row_19 (c : Fin 24) : (C4) 19 c = if c = 11 then 2 else if c = 12 then (-2) else if c = 19 then 2 else 0 := by
  fin_cases c
  · simpa using C4_19_0
  · simpa using C4_19_1
  · simpa using C4_19_2
  · simpa using C4_19_3
  · simpa using C4_19_4
  · simpa using C4_19_5
  · simpa using C4_19_6
  · simpa using C4_19_7
  · simpa using C4_19_8
  · simpa using C4_19_9
  · simpa using C4_19_10
  · simpa using C4_19_11
  · simpa using C4_19_12
  · simpa using C4_19_13
  · simpa using C4_19_14
  · simpa using C4_19_15
  · simpa using C4_19_16
  · simpa using C4_19_17
  · simpa using C4_19_18
  · simpa using C4_19_19
  · simpa using C4_19_20
  · simpa using C4_19_21
  · simpa using C4_19_22
  · simpa using C4_19_23
theorem C2_18_0 : (C2) 18 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_1 : (C2) 18 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_2 : (C2) 18 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_3 : (C2) 18 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_4 : (C2) 18 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_5 : (C2) 18 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_6 : (C2) 18 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_7 : (C2) 18 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_8 : (C2) 18 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_9 : (C2) 18 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_10 : (C2) 18 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_11 : (C2) 18 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_12 : (C2) 18 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_13 : (C2) 18 13 = 8 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_14 : (C2) 18 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_15 : (C2) 18 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_16 : (C2) 18 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_17 : (C2) 18 17 = 8 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_18 : (C2) 18 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_19 : (C2) 18 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_20 : (C2) 18 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_21 : (C2) 18 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_22 : (C2) 18 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_18_23 : (C2) 18 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_row_18 (c : Fin 24) : (C2) 18 c = if c = 13 then 8 else if c = 17 then 8 else 0 := by
  fin_cases c
  · simpa using C2_18_0
  · simpa using C2_18_1
  · simpa using C2_18_2
  · simpa using C2_18_3
  · simpa using C2_18_4
  · simpa using C2_18_5
  · simpa using C2_18_6
  · simpa using C2_18_7
  · simpa using C2_18_8
  · simpa using C2_18_9
  · simpa using C2_18_10
  · simpa using C2_18_11
  · simpa using C2_18_12
  · simpa using C2_18_13
  · simpa using C2_18_14
  · simpa using C2_18_15
  · simpa using C2_18_16
  · simpa using C2_18_17
  · simpa using C2_18_18
  · simpa using C2_18_19
  · simpa using C2_18_20
  · simpa using C2_18_21
  · simpa using C2_18_22
  · simpa using C2_18_23
theorem C2_19_0 : (C2) 19 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_1 : (C2) 19 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_2 : (C2) 19 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_3 : (C2) 19 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_4 : (C2) 19 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_5 : (C2) 19 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_6 : (C2) 19 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_7 : (C2) 19 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_8 : (C2) 19 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_9 : (C2) 19 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_10 : (C2) 19 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_11 : (C2) 19 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_12 : (C2) 19 12 = (-8) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_13 : (C2) 19 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_14 : (C2) 19 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_15 : (C2) 19 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_16 : (C2) 19 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_17 : (C2) 19 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_18 : (C2) 19 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_19 : (C2) 19 19 = 8 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_20 : (C2) 19 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_21 : (C2) 19 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_22 : (C2) 19 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_19_23 : (C2) 19 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_row_19 (c : Fin 24) : (C2) 19 c = if c = 12 then (-8) else if c = 19 then 8 else 0 := by
  fin_cases c
  · simpa using C2_19_0
  · simpa using C2_19_1
  · simpa using C2_19_2
  · simpa using C2_19_3
  · simpa using C2_19_4
  · simpa using C2_19_5
  · simpa using C2_19_6
  · simpa using C2_19_7
  · simpa using C2_19_8
  · simpa using C2_19_9
  · simpa using C2_19_10
  · simpa using C2_19_11
  · simpa using C2_19_12
  · simpa using C2_19_13
  · simpa using C2_19_14
  · simpa using C2_19_15
  · simpa using C2_19_16
  · simpa using C2_19_17
  · simpa using C2_19_18
  · simpa using C2_19_19
  · simpa using C2_19_20
  · simpa using C2_19_21
  · simpa using C2_19_22
  · simpa using C2_19_23
theorem C1_18_0 : (C1) 18 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_1 : (C1) 18 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_2 : (C1) 18 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_3 : (C1) 18 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_4 : (C1) 18 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_5 : (C1) 18 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_6 : (C1) 18 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_7 : (C1) 18 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_8 : (C1) 18 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_9 : (C1) 18 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_10 : (C1) 18 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_11 : (C1) 18 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_12 : (C1) 18 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_13 : (C1) 18 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_14 : (C1) 18 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_15 : (C1) 18 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_16 : (C1) 18 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_17 : (C1) 18 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_18 : (C1) 18 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_19 : (C1) 18 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_20 : (C1) 18 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_21 : (C1) 18 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_22 : (C1) 18 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_18_23 : (C1) 18 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_row_18 (c : Fin 24) : (C1) 18 c = 0 := by
  fin_cases c
  · simpa using C1_18_0
  · simpa using C1_18_1
  · simpa using C1_18_2
  · simpa using C1_18_3
  · simpa using C1_18_4
  · simpa using C1_18_5
  · simpa using C1_18_6
  · simpa using C1_18_7
  · simpa using C1_18_8
  · simpa using C1_18_9
  · simpa using C1_18_10
  · simpa using C1_18_11
  · simpa using C1_18_12
  · simpa using C1_18_13
  · simpa using C1_18_14
  · simpa using C1_18_15
  · simpa using C1_18_16
  · simpa using C1_18_17
  · simpa using C1_18_18
  · simpa using C1_18_19
  · simpa using C1_18_20
  · simpa using C1_18_21
  · simpa using C1_18_22
  · simpa using C1_18_23
theorem C1_19_0 : (C1) 19 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_1 : (C1) 19 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_2 : (C1) 19 2 = (32 / 3 : ℝ) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_3 : (C1) 19 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_4 : (C1) 19 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_5 : (C1) 19 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_6 : (C1) 19 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_7 : (C1) 19 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_8 : (C1) 19 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_9 : (C1) 19 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_10 : (C1) 19 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_11 : (C1) 19 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_12 : (C1) 19 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_13 : (C1) 19 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_14 : (C1) 19 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_15 : (C1) 19 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_16 : (C1) 19 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_17 : (C1) 19 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_18 : (C1) 19 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_19 : (C1) 19 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_20 : (C1) 19 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_21 : (C1) 19 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_22 : (C1) 19 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_19_23 : (C1) 19 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_row_19 (c : Fin 24) : (C1) 19 c = if c = 2 then (32 / 3 : ℝ) else 0 := by
  fin_cases c
  · simpa using C1_19_0
  · simpa using C1_19_1
  · simpa using C1_19_2
  · simpa using C1_19_3
  · simpa using C1_19_4
  · simpa using C1_19_5
  · simpa using C1_19_6
  · simpa using C1_19_7
  · simpa using C1_19_8
  · simpa using C1_19_9
  · simpa using C1_19_10
  · simpa using C1_19_11
  · simpa using C1_19_12
  · simpa using C1_19_13
  · simpa using C1_19_14
  · simpa using C1_19_15
  · simpa using C1_19_16
  · simpa using C1_19_17
  · simpa using C1_19_18
  · simpa using C1_19_19
  · simpa using C1_19_20
  · simpa using C1_19_21
  · simpa using C1_19_22
  · simpa using C1_19_23
theorem C0_18_0 : (C0) 18 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_1 : (C0) 18 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_2 : (C0) 18 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_3 : (C0) 18 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_4 : (C0) 18 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_5 : (C0) 18 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_6 : (C0) 18 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_7 : (C0) 18 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_8 : (C0) 18 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_9 : (C0) 18 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_10 : (C0) 18 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_11 : (C0) 18 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_12 : (C0) 18 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_13 : (C0) 18 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_14 : (C0) 18 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_15 : (C0) 18 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_16 : (C0) 18 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_17 : (C0) 18 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_18 : (C0) 18 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_19 : (C0) 18 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_20 : (C0) 18 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_21 : (C0) 18 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_22 : (C0) 18 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_18_23 : (C0) 18 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_row_18 (c : Fin 24) : (C0) 18 c = 0 := by
  fin_cases c
  · simpa using C0_18_0
  · simpa using C0_18_1
  · simpa using C0_18_2
  · simpa using C0_18_3
  · simpa using C0_18_4
  · simpa using C0_18_5
  · simpa using C0_18_6
  · simpa using C0_18_7
  · simpa using C0_18_8
  · simpa using C0_18_9
  · simpa using C0_18_10
  · simpa using C0_18_11
  · simpa using C0_18_12
  · simpa using C0_18_13
  · simpa using C0_18_14
  · simpa using C0_18_15
  · simpa using C0_18_16
  · simpa using C0_18_17
  · simpa using C0_18_18
  · simpa using C0_18_19
  · simpa using C0_18_20
  · simpa using C0_18_21
  · simpa using C0_18_22
  · simpa using C0_18_23
theorem C0_19_0 : (C0) 19 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_1 : (C0) 19 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_2 : (C0) 19 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_3 : (C0) 19 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_4 : (C0) 19 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_5 : (C0) 19 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_6 : (C0) 19 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_7 : (C0) 19 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_8 : (C0) 19 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_9 : (C0) 19 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_10 : (C0) 19 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_11 : (C0) 19 11 = (32 / 3 : ℝ) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_12 : (C0) 19 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_13 : (C0) 19 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_14 : (C0) 19 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_15 : (C0) 19 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_16 : (C0) 19 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_17 : (C0) 19 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_18 : (C0) 19 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_19 : (C0) 19 19 = 16 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_20 : (C0) 19 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_21 : (C0) 19 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_22 : (C0) 19 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_19_23 : (C0) 19 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_row_19 (c : Fin 24) : (C0) 19 c = if c = 11 then (32 / 3 : ℝ) else if c = 19 then 16 else 0 := by
  fin_cases c
  · simpa using C0_19_0
  · simpa using C0_19_1
  · simpa using C0_19_2
  · simpa using C0_19_3
  · simpa using C0_19_4
  · simpa using C0_19_5
  · simpa using C0_19_6
  · simpa using C0_19_7
  · simpa using C0_19_8
  · simpa using C0_19_9
  · simpa using C0_19_10
  · simpa using C0_19_11
  · simpa using C0_19_12
  · simpa using C0_19_13
  · simpa using C0_19_14
  · simpa using C0_19_15
  · simpa using C0_19_16
  · simpa using C0_19_17
  · simpa using C0_19_18
  · simpa using C0_19_19
  · simpa using C0_19_20
  · simpa using C0_19_21
  · simpa using C0_19_22
  · simpa using C0_19_23
end CPhysLow074Mode3Rows18_19Clearing240
