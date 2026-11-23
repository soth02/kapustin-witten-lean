import CPhysLow074Mode3Rows12_13PortAlgebra240
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows12_13Clearing240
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
theorem G_12_0 : (G) 12 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_1 : (G) 12 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_2 : (G) 12 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_3 : (G) 12 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_4 : (G) 12 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_5 : (G) 12 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_6 : (G) 12 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_7 : (G) 12 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_8 : (G) 12 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_9 : (G) 12 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_10 : (G) 12 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_11 : (G) 12 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_12 : (G) 12 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_13 : (G) 12 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_14 : (G) 12 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_15 : (G) 12 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_16 : (G) 12 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_17 : (G) 12 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_18 : (G) 12 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_19 : (G) 12 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_20 : (G) 12 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_21 : (G) 12 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_22 : (G) 12 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_12_23 : (G) 12 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_row_12 (c : Fin 24) : (G) 12 c = 0 := by
  fin_cases c
  · simpa using G_12_0
  · simpa using G_12_1
  · simpa using G_12_2
  · simpa using G_12_3
  · simpa using G_12_4
  · simpa using G_12_5
  · simpa using G_12_6
  · simpa using G_12_7
  · simpa using G_12_8
  · simpa using G_12_9
  · simpa using G_12_10
  · simpa using G_12_11
  · simpa using G_12_12
  · simpa using G_12_13
  · simpa using G_12_14
  · simpa using G_12_15
  · simpa using G_12_16
  · simpa using G_12_17
  · simpa using G_12_18
  · simpa using G_12_19
  · simpa using G_12_20
  · simpa using G_12_21
  · simpa using G_12_22
  · simpa using G_12_23
theorem G_13_0 : (G) 13 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_1 : (G) 13 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_2 : (G) 13 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_3 : (G) 13 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_4 : (G) 13 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_5 : (G) 13 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_6 : (G) 13 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_7 : (G) 13 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_8 : (G) 13 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_9 : (G) 13 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_10 : (G) 13 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_11 : (G) 13 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_12 : (G) 13 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_13 : (G) 13 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_14 : (G) 13 14 = (-1) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_15 : (G) 13 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_16 : (G) 13 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_17 : (G) 13 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_18 : (G) 13 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_19 : (G) 13 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_20 : (G) 13 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_21 : (G) 13 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_22 : (G) 13 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_13_23 : (G) 13 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem G_row_13 (c : Fin 24) : (G) 13 c = if c = 14 then (-1) else 0 := by
  fin_cases c
  · simpa using G_13_0
  · simpa using G_13_1
  · simpa using G_13_2
  · simpa using G_13_3
  · simpa using G_13_4
  · simpa using G_13_5
  · simpa using G_13_6
  · simpa using G_13_7
  · simpa using G_13_8
  · simpa using G_13_9
  · simpa using G_13_10
  · simpa using G_13_11
  · simpa using G_13_12
  · simpa using G_13_13
  · simpa using G_13_14
  · simpa using G_13_15
  · simpa using G_13_16
  · simpa using G_13_17
  · simpa using G_13_18
  · simpa using G_13_19
  · simpa using G_13_20
  · simpa using G_13_21
  · simpa using G_13_22
  · simpa using G_13_23
theorem L_12_0 : (L) 12 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_1 : (L) 12 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_2 : (L) 12 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_3 : (L) 12 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_4 : (L) 12 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_5 : (L) 12 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_6 : (L) 12 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_7 : (L) 12 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_8 : (L) 12 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_9 : (L) 12 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_10 : (L) 12 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_11 : (L) 12 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_12 : (L) 12 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_13 : (L) 12 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_14 : (L) 12 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_15 : (L) 12 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_16 : (L) 12 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_17 : (L) 12 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_18 : (L) 12 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_19 : (L) 12 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_20 : (L) 12 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_21 : (L) 12 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_22 : (L) 12 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_12_23 : (L) 12 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_row_12 (c : Fin 24) : (L) 12 c = 0 := by
  fin_cases c
  · simpa using L_12_0
  · simpa using L_12_1
  · simpa using L_12_2
  · simpa using L_12_3
  · simpa using L_12_4
  · simpa using L_12_5
  · simpa using L_12_6
  · simpa using L_12_7
  · simpa using L_12_8
  · simpa using L_12_9
  · simpa using L_12_10
  · simpa using L_12_11
  · simpa using L_12_12
  · simpa using L_12_13
  · simpa using L_12_14
  · simpa using L_12_15
  · simpa using L_12_16
  · simpa using L_12_17
  · simpa using L_12_18
  · simpa using L_12_19
  · simpa using L_12_20
  · simpa using L_12_21
  · simpa using L_12_22
  · simpa using L_12_23
theorem L_13_0 : (L) 13 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_1 : (L) 13 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_2 : (L) 13 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_3 : (L) 13 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_4 : (L) 13 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_5 : (L) 13 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_6 : (L) 13 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_7 : (L) 13 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_8 : (L) 13 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_9 : (L) 13 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_10 : (L) 13 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_11 : (L) 13 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_12 : (L) 13 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_13 : (L) 13 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_14 : (L) 13 14 = (-1) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_15 : (L) 13 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_16 : (L) 13 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_17 : (L) 13 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_18 : (L) 13 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_19 : (L) 13 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_20 : (L) 13 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_21 : (L) 13 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_22 : (L) 13 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_13_23 : (L) 13 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem L_row_13 (c : Fin 24) : (L) 13 c = if c = 14 then (-1) else 0 := by
  fin_cases c
  · simpa using L_13_0
  · simpa using L_13_1
  · simpa using L_13_2
  · simpa using L_13_3
  · simpa using L_13_4
  · simpa using L_13_5
  · simpa using L_13_6
  · simpa using L_13_7
  · simpa using L_13_8
  · simpa using L_13_9
  · simpa using L_13_10
  · simpa using L_13_11
  · simpa using L_13_12
  · simpa using L_13_13
  · simpa using L_13_14
  · simpa using L_13_15
  · simpa using L_13_16
  · simpa using L_13_17
  · simpa using L_13_18
  · simpa using L_13_19
  · simpa using L_13_20
  · simpa using L_13_21
  · simpa using L_13_22
  · simpa using L_13_23
theorem GG_12_0 : (G * G) 12 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_1 : (G * G) 12 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_2 : (G * G) 12 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_3 : (G * G) 12 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_4 : (G * G) 12 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_5 : (G * G) 12 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_6 : (G * G) 12 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_7 : (G * G) 12 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_8 : (G * G) 12 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_9 : (G * G) 12 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_10 : (G * G) 12 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_11 : (G * G) 12 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_12 : (G * G) 12 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_13 : (G * G) 12 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_14 : (G * G) 12 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_15 : (G * G) 12 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_16 : (G * G) 12 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_17 : (G * G) 12 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_18 : (G * G) 12 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_19 : (G * G) 12 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_20 : (G * G) 12 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_21 : (G * G) 12 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_22 : (G * G) 12 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_12_23 : (G * G) 12 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_row_12 (c : Fin 24) : (G * G) 12 c = 0 := by
  fin_cases c
  · simpa using GG_12_0
  · simpa using GG_12_1
  · simpa using GG_12_2
  · simpa using GG_12_3
  · simpa using GG_12_4
  · simpa using GG_12_5
  · simpa using GG_12_6
  · simpa using GG_12_7
  · simpa using GG_12_8
  · simpa using GG_12_9
  · simpa using GG_12_10
  · simpa using GG_12_11
  · simpa using GG_12_12
  · simpa using GG_12_13
  · simpa using GG_12_14
  · simpa using GG_12_15
  · simpa using GG_12_16
  · simpa using GG_12_17
  · simpa using GG_12_18
  · simpa using GG_12_19
  · simpa using GG_12_20
  · simpa using GG_12_21
  · simpa using GG_12_22
  · simpa using GG_12_23
theorem GG_13_0 : (G * G) 13 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_1 : (G * G) 13 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_2 : (G * G) 13 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_3 : (G * G) 13 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_4 : (G * G) 13 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_5 : (G * G) 13 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_6 : (G * G) 13 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_7 : (G * G) 13 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_8 : (G * G) 13 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_9 : (G * G) 13 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_10 : (G * G) 13 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_11 : (G * G) 13 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_12 : (G * G) 13 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_13 : (G * G) 13 13 = (-1) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_14 : (G * G) 13 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_15 : (G * G) 13 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_16 : (G * G) 13 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_17 : (G * G) 13 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_18 : (G * G) 13 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_19 : (G * G) 13 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_20 : (G * G) 13 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_21 : (G * G) 13 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_22 : (G * G) 13 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_13_23 : (G * G) 13 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GG_row_13 (c : Fin 24) : (G * G) 13 c = if c = 13 then (-1) else 0 := by
  fin_cases c
  · simpa using GG_13_0
  · simpa using GG_13_1
  · simpa using GG_13_2
  · simpa using GG_13_3
  · simpa using GG_13_4
  · simpa using GG_13_5
  · simpa using GG_13_6
  · simpa using GG_13_7
  · simpa using GG_13_8
  · simpa using GG_13_9
  · simpa using GG_13_10
  · simpa using GG_13_11
  · simpa using GG_13_12
  · simpa using GG_13_13
  · simpa using GG_13_14
  · simpa using GG_13_15
  · simpa using GG_13_16
  · simpa using GG_13_17
  · simpa using GG_13_18
  · simpa using GG_13_19
  · simpa using GG_13_20
  · simpa using GG_13_21
  · simpa using GG_13_22
  · simpa using GG_13_23
theorem GL_12_0 : (G * L) 12 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_1 : (G * L) 12 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_2 : (G * L) 12 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_3 : (G * L) 12 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_4 : (G * L) 12 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_5 : (G * L) 12 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_6 : (G * L) 12 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_7 : (G * L) 12 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_8 : (G * L) 12 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_9 : (G * L) 12 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_10 : (G * L) 12 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_11 : (G * L) 12 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_12 : (G * L) 12 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_13 : (G * L) 12 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_14 : (G * L) 12 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_15 : (G * L) 12 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_16 : (G * L) 12 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_17 : (G * L) 12 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_18 : (G * L) 12 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_19 : (G * L) 12 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_20 : (G * L) 12 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_21 : (G * L) 12 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_22 : (G * L) 12 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_12_23 : (G * L) 12 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_row_12 (c : Fin 24) : (G * L) 12 c = 0 := by
  fin_cases c
  · simpa using GL_12_0
  · simpa using GL_12_1
  · simpa using GL_12_2
  · simpa using GL_12_3
  · simpa using GL_12_4
  · simpa using GL_12_5
  · simpa using GL_12_6
  · simpa using GL_12_7
  · simpa using GL_12_8
  · simpa using GL_12_9
  · simpa using GL_12_10
  · simpa using GL_12_11
  · simpa using GL_12_12
  · simpa using GL_12_13
  · simpa using GL_12_14
  · simpa using GL_12_15
  · simpa using GL_12_16
  · simpa using GL_12_17
  · simpa using GL_12_18
  · simpa using GL_12_19
  · simpa using GL_12_20
  · simpa using GL_12_21
  · simpa using GL_12_22
  · simpa using GL_12_23
theorem GL_13_0 : (G * L) 13 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_1 : (G * L) 13 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_2 : (G * L) 13 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_3 : (G * L) 13 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_4 : (G * L) 13 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_5 : (G * L) 13 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_6 : (G * L) 13 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_7 : (G * L) 13 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_8 : (G * L) 13 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_9 : (G * L) 13 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_10 : (G * L) 13 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_11 : (G * L) 13 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_12 : (G * L) 13 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_13 : (G * L) 13 13 = (-1) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_14 : (G * L) 13 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_15 : (G * L) 13 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_16 : (G * L) 13 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_17 : (G * L) 13 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_18 : (G * L) 13 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_19 : (G * L) 13 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_20 : (G * L) 13 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_21 : (G * L) 13 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_22 : (G * L) 13 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_13_23 : (G * L) 13 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem GL_row_13 (c : Fin 24) : (G * L) 13 c = if c = 13 then (-1) else 0 := by
  fin_cases c
  · simpa using GL_13_0
  · simpa using GL_13_1
  · simpa using GL_13_2
  · simpa using GL_13_3
  · simpa using GL_13_4
  · simpa using GL_13_5
  · simpa using GL_13_6
  · simpa using GL_13_7
  · simpa using GL_13_8
  · simpa using GL_13_9
  · simpa using GL_13_10
  · simpa using GL_13_11
  · simpa using GL_13_12
  · simpa using GL_13_13
  · simpa using GL_13_14
  · simpa using GL_13_15
  · simpa using GL_13_16
  · simpa using GL_13_17
  · simpa using GL_13_18
  · simpa using GL_13_19
  · simpa using GL_13_20
  · simpa using GL_13_21
  · simpa using GL_13_22
  · simpa using GL_13_23
theorem LL_12_0 : (L * L) 12 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_1 : (L * L) 12 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_2 : (L * L) 12 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_3 : (L * L) 12 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_4 : (L * L) 12 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_5 : (L * L) 12 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_6 : (L * L) 12 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_7 : (L * L) 12 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_8 : (L * L) 12 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_9 : (L * L) 12 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_10 : (L * L) 12 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_11 : (L * L) 12 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_12 : (L * L) 12 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_13 : (L * L) 12 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_14 : (L * L) 12 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_15 : (L * L) 12 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_16 : (L * L) 12 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_17 : (L * L) 12 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_18 : (L * L) 12 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_19 : (L * L) 12 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_20 : (L * L) 12 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_21 : (L * L) 12 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_22 : (L * L) 12 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_12_23 : (L * L) 12 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_row_12 (c : Fin 24) : (L * L) 12 c = 0 := by
  fin_cases c
  · simpa using LL_12_0
  · simpa using LL_12_1
  · simpa using LL_12_2
  · simpa using LL_12_3
  · simpa using LL_12_4
  · simpa using LL_12_5
  · simpa using LL_12_6
  · simpa using LL_12_7
  · simpa using LL_12_8
  · simpa using LL_12_9
  · simpa using LL_12_10
  · simpa using LL_12_11
  · simpa using LL_12_12
  · simpa using LL_12_13
  · simpa using LL_12_14
  · simpa using LL_12_15
  · simpa using LL_12_16
  · simpa using LL_12_17
  · simpa using LL_12_18
  · simpa using LL_12_19
  · simpa using LL_12_20
  · simpa using LL_12_21
  · simpa using LL_12_22
  · simpa using LL_12_23
theorem LL_13_0 : (L * L) 13 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_1 : (L * L) 13 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_2 : (L * L) 13 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_3 : (L * L) 13 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_4 : (L * L) 13 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_5 : (L * L) 13 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_6 : (L * L) 13 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_7 : (L * L) 13 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_8 : (L * L) 13 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_9 : (L * L) 13 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_10 : (L * L) 13 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_11 : (L * L) 13 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_12 : (L * L) 13 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_13 : (L * L) 13 13 = (-1) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_14 : (L * L) 13 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_15 : (L * L) 13 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_16 : (L * L) 13 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_17 : (L * L) 13 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_18 : (L * L) 13 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_19 : (L * L) 13 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_20 : (L * L) 13 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_21 : (L * L) 13 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_22 : (L * L) 13 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_13_23 : (L * L) 13 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem LL_row_13 (c : Fin 24) : (L * L) 13 c = if c = 13 then (-1) else 0 := by
  fin_cases c
  · simpa using LL_13_0
  · simpa using LL_13_1
  · simpa using LL_13_2
  · simpa using LL_13_3
  · simpa using LL_13_4
  · simpa using LL_13_5
  · simpa using LL_13_6
  · simpa using LL_13_7
  · simpa using LL_13_8
  · simpa using LL_13_9
  · simpa using LL_13_10
  · simpa using LL_13_11
  · simpa using LL_13_12
  · simpa using LL_13_13
  · simpa using LL_13_14
  · simpa using LL_13_15
  · simpa using LL_13_16
  · simpa using LL_13_17
  · simpa using LL_13_18
  · simpa using LL_13_19
  · simpa using LL_13_20
  · simpa using LL_13_21
  · simpa using LL_13_22
  · simpa using LL_13_23
theorem C4_12_0 : (C4) 12 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_1 : (C4) 12 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_2 : (C4) 12 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_3 : (C4) 12 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_4 : (C4) 12 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_5 : (C4) 12 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_6 : (C4) 12 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_7 : (C4) 12 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_8 : (C4) 12 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_9 : (C4) 12 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_10 : (C4) 12 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_11 : (C4) 12 11 = (-2) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_12 : (C4) 12 12 = 2 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_13 : (C4) 12 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_14 : (C4) 12 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_15 : (C4) 12 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_16 : (C4) 12 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_17 : (C4) 12 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_18 : (C4) 12 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_19 : (C4) 12 19 = (-2) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_20 : (C4) 12 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_21 : (C4) 12 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_22 : (C4) 12 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_12_23 : (C4) 12 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_row_12 (c : Fin 24) : (C4) 12 c = if c = 11 then (-2) else if c = 12 then 2 else if c = 19 then (-2) else 0 := by
  fin_cases c
  · simpa using C4_12_0
  · simpa using C4_12_1
  · simpa using C4_12_2
  · simpa using C4_12_3
  · simpa using C4_12_4
  · simpa using C4_12_5
  · simpa using C4_12_6
  · simpa using C4_12_7
  · simpa using C4_12_8
  · simpa using C4_12_9
  · simpa using C4_12_10
  · simpa using C4_12_11
  · simpa using C4_12_12
  · simpa using C4_12_13
  · simpa using C4_12_14
  · simpa using C4_12_15
  · simpa using C4_12_16
  · simpa using C4_12_17
  · simpa using C4_12_18
  · simpa using C4_12_19
  · simpa using C4_12_20
  · simpa using C4_12_21
  · simpa using C4_12_22
  · simpa using C4_12_23
theorem C4_13_0 : (C4) 13 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_1 : (C4) 13 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_2 : (C4) 13 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_3 : (C4) 13 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_4 : (C4) 13 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_5 : (C4) 13 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_6 : (C4) 13 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_7 : (C4) 13 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_8 : (C4) 13 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_9 : (C4) 13 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_10 : (C4) 13 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_11 : (C4) 13 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_12 : (C4) 13 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_13 : (C4) 13 13 = 2 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_14 : (C4) 13 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_15 : (C4) 13 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_16 : (C4) 13 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_17 : (C4) 13 17 = 2 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_18 : (C4) 13 18 = 2 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_19 : (C4) 13 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_20 : (C4) 13 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_21 : (C4) 13 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_22 : (C4) 13 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_13_23 : (C4) 13 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C4_row_13 (c : Fin 24) : (C4) 13 c = if c = 13 then 2 else if c = 17 then 2 else if c = 18 then 2 else 0 := by
  fin_cases c
  · simpa using C4_13_0
  · simpa using C4_13_1
  · simpa using C4_13_2
  · simpa using C4_13_3
  · simpa using C4_13_4
  · simpa using C4_13_5
  · simpa using C4_13_6
  · simpa using C4_13_7
  · simpa using C4_13_8
  · simpa using C4_13_9
  · simpa using C4_13_10
  · simpa using C4_13_11
  · simpa using C4_13_12
  · simpa using C4_13_13
  · simpa using C4_13_14
  · simpa using C4_13_15
  · simpa using C4_13_16
  · simpa using C4_13_17
  · simpa using C4_13_18
  · simpa using C4_13_19
  · simpa using C4_13_20
  · simpa using C4_13_21
  · simpa using C4_13_22
  · simpa using C4_13_23
theorem C2_12_0 : (C2) 12 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_1 : (C2) 12 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_2 : (C2) 12 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_3 : (C2) 12 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_4 : (C2) 12 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_5 : (C2) 12 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_6 : (C2) 12 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_7 : (C2) 12 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_8 : (C2) 12 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_9 : (C2) 12 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_10 : (C2) 12 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_11 : (C2) 12 11 = (-8) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_12 : (C2) 12 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_13 : (C2) 12 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_14 : (C2) 12 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_15 : (C2) 12 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_16 : (C2) 12 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_17 : (C2) 12 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_18 : (C2) 12 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_19 : (C2) 12 19 = (-8) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_20 : (C2) 12 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_21 : (C2) 12 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_22 : (C2) 12 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_12_23 : (C2) 12 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_row_12 (c : Fin 24) : (C2) 12 c = if c = 11 then (-8) else if c = 19 then (-8) else 0 := by
  fin_cases c
  · simpa using C2_12_0
  · simpa using C2_12_1
  · simpa using C2_12_2
  · simpa using C2_12_3
  · simpa using C2_12_4
  · simpa using C2_12_5
  · simpa using C2_12_6
  · simpa using C2_12_7
  · simpa using C2_12_8
  · simpa using C2_12_9
  · simpa using C2_12_10
  · simpa using C2_12_11
  · simpa using C2_12_12
  · simpa using C2_12_13
  · simpa using C2_12_14
  · simpa using C2_12_15
  · simpa using C2_12_16
  · simpa using C2_12_17
  · simpa using C2_12_18
  · simpa using C2_12_19
  · simpa using C2_12_20
  · simpa using C2_12_21
  · simpa using C2_12_22
  · simpa using C2_12_23
theorem C2_13_0 : (C2) 13 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_1 : (C2) 13 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_2 : (C2) 13 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_3 : (C2) 13 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_4 : (C2) 13 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_5 : (C2) 13 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_6 : (C2) 13 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_7 : (C2) 13 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_8 : (C2) 13 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_9 : (C2) 13 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_10 : (C2) 13 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_11 : (C2) 13 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_12 : (C2) 13 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_13 : (C2) 13 13 = 8 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_14 : (C2) 13 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_15 : (C2) 13 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_16 : (C2) 13 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_17 : (C2) 13 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_18 : (C2) 13 18 = 8 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_19 : (C2) 13 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_20 : (C2) 13 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_21 : (C2) 13 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_22 : (C2) 13 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_13_23 : (C2) 13 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C2_row_13 (c : Fin 24) : (C2) 13 c = if c = 13 then 8 else if c = 18 then 8 else 0 := by
  fin_cases c
  · simpa using C2_13_0
  · simpa using C2_13_1
  · simpa using C2_13_2
  · simpa using C2_13_3
  · simpa using C2_13_4
  · simpa using C2_13_5
  · simpa using C2_13_6
  · simpa using C2_13_7
  · simpa using C2_13_8
  · simpa using C2_13_9
  · simpa using C2_13_10
  · simpa using C2_13_11
  · simpa using C2_13_12
  · simpa using C2_13_13
  · simpa using C2_13_14
  · simpa using C2_13_15
  · simpa using C2_13_16
  · simpa using C2_13_17
  · simpa using C2_13_18
  · simpa using C2_13_19
  · simpa using C2_13_20
  · simpa using C2_13_21
  · simpa using C2_13_22
  · simpa using C2_13_23
theorem C1_12_0 : (C1) 12 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_1 : (C1) 12 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_2 : (C1) 12 2 = (16 / 3 : ℝ) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
  <;> (try simp only [Finset.filter_singleton])
  <;> (try simp +decide)
  <;> norm_num
theorem C1_12_3 : (C1) 12 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_4 : (C1) 12 4 = (-16 / 3 : ℝ) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
  <;> (try simp only [Finset.filter_singleton])
  <;> (try simp +decide)
  <;> norm_num
theorem C1_12_5 : (C1) 12 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_6 : (C1) 12 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_7 : (C1) 12 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_8 : (C1) 12 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_9 : (C1) 12 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_10 : (C1) 12 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_11 : (C1) 12 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_12 : (C1) 12 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_13 : (C1) 12 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_14 : (C1) 12 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_15 : (C1) 12 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_16 : (C1) 12 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_17 : (C1) 12 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_18 : (C1) 12 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_19 : (C1) 12 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_20 : (C1) 12 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_21 : (C1) 12 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_22 : (C1) 12 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_12_23 : (C1) 12 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_row_12 (c : Fin 24) : (C1) 12 c = if c = 2 then (16 / 3 : ℝ) else if c = 4 then (-16 / 3 : ℝ) else 0 := by
  fin_cases c
  · simpa using C1_12_0
  · simpa using C1_12_1
  · simpa using C1_12_2
  · simpa using C1_12_3
  · simpa using C1_12_4
  · simpa using C1_12_5
  · simpa using C1_12_6
  · simpa using C1_12_7
  · simpa using C1_12_8
  · simpa using C1_12_9
  · simpa using C1_12_10
  · simpa using C1_12_11
  · simpa using C1_12_12
  · simpa using C1_12_13
  · simpa using C1_12_14
  · simpa using C1_12_15
  · simpa using C1_12_16
  · simpa using C1_12_17
  · simpa using C1_12_18
  · simpa using C1_12_19
  · simpa using C1_12_20
  · simpa using C1_12_21
  · simpa using C1_12_22
  · simpa using C1_12_23
theorem C1_13_0 : (C1) 13 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_1 : (C1) 13 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_2 : (C1) 13 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_3 : (C1) 13 3 = (16 / 3 : ℝ) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
  <;> (try simp only [Finset.filter_singleton])
  <;> (try simp +decide)
  <;> norm_num
theorem C1_13_4 : (C1) 13 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_5 : (C1) 13 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_6 : (C1) 13 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_7 : (C1) 13 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_8 : (C1) 13 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
  <;> (try simp only [Finset.filter_singleton])
  <;> (try simp +decide)
  <;> norm_num
theorem C1_13_9 : (C1) 13 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_10 : (C1) 13 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_11 : (C1) 13 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_12 : (C1) 13 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_13 : (C1) 13 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_14 : (C1) 13 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_15 : (C1) 13 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_16 : (C1) 13 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_17 : (C1) 13 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_18 : (C1) 13 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_19 : (C1) 13 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_20 : (C1) 13 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_21 : (C1) 13 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_22 : (C1) 13 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_13_23 : (C1) 13 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C1_row_13 (c : Fin 24) : (C1) 13 c = if c = 3 then (16 / 3 : ℝ) else 0 := by
  fin_cases c
  · simpa using C1_13_0
  · simpa using C1_13_1
  · simpa using C1_13_2
  · simpa using C1_13_3
  · simpa using C1_13_4
  · simpa using C1_13_5
  · simpa using C1_13_6
  · simpa using C1_13_7
  · simpa using C1_13_8
  · simpa using C1_13_9
  · simpa using C1_13_10
  · simpa using C1_13_11
  · simpa using C1_13_12
  · simpa using C1_13_13
  · simpa using C1_13_14
  · simpa using C1_13_15
  · simpa using C1_13_16
  · simpa using C1_13_17
  · simpa using C1_13_18
  · simpa using C1_13_19
  · simpa using C1_13_20
  · simpa using C1_13_21
  · simpa using C1_13_22
  · simpa using C1_13_23
theorem C0_12_0 : (C0) 12 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_1 : (C0) 12 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_2 : (C0) 12 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_3 : (C0) 12 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_4 : (C0) 12 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_5 : (C0) 12 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_6 : (C0) 12 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_7 : (C0) 12 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_8 : (C0) 12 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_9 : (C0) 12 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_10 : (C0) 12 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_11 : (C0) 12 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_12 : (C0) 12 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_13 : (C0) 12 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_14 : (C0) 12 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_15 : (C0) 12 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_16 : (C0) 12 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_17 : (C0) 12 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_18 : (C0) 12 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_19 : (C0) 12 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_20 : (C0) 12 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_21 : (C0) 12 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_22 : (C0) 12 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_12_23 : (C0) 12 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_row_12 (c : Fin 24) : (C0) 12 c = 0 := by
  fin_cases c
  · simpa using C0_12_0
  · simpa using C0_12_1
  · simpa using C0_12_2
  · simpa using C0_12_3
  · simpa using C0_12_4
  · simpa using C0_12_5
  · simpa using C0_12_6
  · simpa using C0_12_7
  · simpa using C0_12_8
  · simpa using C0_12_9
  · simpa using C0_12_10
  · simpa using C0_12_11
  · simpa using C0_12_12
  · simpa using C0_12_13
  · simpa using C0_12_14
  · simpa using C0_12_15
  · simpa using C0_12_16
  · simpa using C0_12_17
  · simpa using C0_12_18
  · simpa using C0_12_19
  · simpa using C0_12_20
  · simpa using C0_12_21
  · simpa using C0_12_22
  · simpa using C0_12_23
theorem C0_13_0 : (C0) 13 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_1 : (C0) 13 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_2 : (C0) 13 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_3 : (C0) 13 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_4 : (C0) 13 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_5 : (C0) 13 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_6 : (C0) 13 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_7 : (C0) 13 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_8 : (C0) 13 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_9 : (C0) 13 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_10 : (C0) 13 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_11 : (C0) 13 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_12 : (C0) 13 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_13 : (C0) 13 13 = 16 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_14 : (C0) 13 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_15 : (C0) 13 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_16 : (C0) 13 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_17 : (C0) 13 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_18 : (C0) 13 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_19 : (C0) 13 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_20 : (C0) 13 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_21 : (C0) 13 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_22 : (C0) 13 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_13_23 : (C0) 13 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
theorem C0_row_13 (c : Fin 24) : (C0) 13 c = if c = 13 then 16 else 0 := by
  fin_cases c
  · simpa using C0_13_0
  · simpa using C0_13_1
  · simpa using C0_13_2
  · simpa using C0_13_3
  · simpa using C0_13_4
  · simpa using C0_13_5
  · simpa using C0_13_6
  · simpa using C0_13_7
  · simpa using C0_13_8
  · simpa using C0_13_9
  · simpa using C0_13_10
  · simpa using C0_13_11
  · simpa using C0_13_12
  · simpa using C0_13_13
  · simpa using C0_13_14
  · simpa using C0_13_15
  · simpa using C0_13_16
  · simpa using C0_13_17
  · simpa using C0_13_18
  · simpa using C0_13_19
  · simpa using C0_13_20
  · simpa using C0_13_21
  · simpa using C0_13_22
  · simpa using C0_13_23
end CPhysLow074Mode3Rows12_13Clearing240
