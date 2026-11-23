import CPhysLow074Mode3Rows08_09PortAlgebra240
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows08_09Clearing240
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

theorem G_8_0 : (G) 8 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_1 : (G) 8 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_2 : (G) 8 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_3 : (G) 8 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_4 : (G) 8 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_5 : (G) 8 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_6 : (G) 8 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_7 : (G) 8 7 = 1 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_8 : (G) 8 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_9 : (G) 8 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_10 : (G) 8 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_11 : (G) 8 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_12 : (G) 8 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_13 : (G) 8 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_14 : (G) 8 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_15 : (G) 8 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_16 : (G) 8 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_17 : (G) 8 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_18 : (G) 8 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_19 : (G) 8 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_20 : (G) 8 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_21 : (G) 8 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_22 : (G) 8 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_8_23 : (G) 8 23 = 1 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_0 : (G) 9 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_1 : (G) 9 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_2 : (G) 9 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_3 : (G) 9 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_4 : (G) 9 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_5 : (G) 9 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_6 : (G) 9 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_7 : (G) 9 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_8 : (G) 9 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_9 : (G) 9 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_10 : (G) 9 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_11 : (G) 9 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_12 : (G) 9 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_13 : (G) 9 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_14 : (G) 9 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_15 : (G) 9 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_16 : (G) 9 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_17 : (G) 9 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_18 : (G) 9 18 = (-1) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_19 : (G) 9 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_20 : (G) 9 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_21 : (G) 9 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_22 : (G) 9 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem G_9_23 : (G) 9 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_0 : (L) 8 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_1 : (L) 8 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_2 : (L) 8 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_3 : (L) 8 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_4 : (L) 8 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_5 : (L) 8 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_6 : (L) 8 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_7 : (L) 8 7 = 1 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_8 : (L) 8 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_9 : (L) 8 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_10 : (L) 8 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_11 : (L) 8 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_12 : (L) 8 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_13 : (L) 8 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_14 : (L) 8 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_15 : (L) 8 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_16 : (L) 8 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_17 : (L) 8 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_18 : (L) 8 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_19 : (L) 8 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_20 : (L) 8 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_21 : (L) 8 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_22 : (L) 8 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_8_23 : (L) 8 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_0 : (L) 9 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_1 : (L) 9 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_2 : (L) 9 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_3 : (L) 9 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_4 : (L) 9 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_5 : (L) 9 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_6 : (L) 9 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_7 : (L) 9 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_8 : (L) 9 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_9 : (L) 9 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_10 : (L) 9 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_11 : (L) 9 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_12 : (L) 9 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_13 : (L) 9 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_14 : (L) 9 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_15 : (L) 9 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_16 : (L) 9 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_17 : (L) 9 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_18 : (L) 9 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_19 : (L) 9 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_20 : (L) 9 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_21 : (L) 9 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_22 : (L) 9 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem L_9_23 : (L) 9 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_0 : (G * G) 8 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_1 : (G * G) 8 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_2 : (G * G) 8 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_3 : (G * G) 8 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_4 : (G * G) 8 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_5 : (G * G) 8 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_6 : (G * G) 8 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_7 : (G * G) 8 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_8 : (G * G) 8 8 = (-2) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_9 : (G * G) 8 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_10 : (G * G) 8 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_11 : (G * G) 8 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_12 : (G * G) 8 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_13 : (G * G) 8 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_14 : (G * G) 8 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_15 : (G * G) 8 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_16 : (G * G) 8 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_17 : (G * G) 8 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_18 : (G * G) 8 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_19 : (G * G) 8 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_20 : (G * G) 8 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_21 : (G * G) 8 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_22 : (G * G) 8 22 = 2 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_8_23 : (G * G) 8 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_0 : (G * G) 9 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_1 : (G * G) 9 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_2 : (G * G) 9 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_3 : (G * G) 9 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_4 : (G * G) 9 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_5 : (G * G) 9 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_6 : (G * G) 9 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_7 : (G * G) 9 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_8 : (G * G) 9 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_9 : (G * G) 9 9 = (-1) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_10 : (G * G) 9 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_11 : (G * G) 9 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_12 : (G * G) 9 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_13 : (G * G) 9 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_14 : (G * G) 9 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_15 : (G * G) 9 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_16 : (G * G) 9 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_17 : (G * G) 9 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_18 : (G * G) 9 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_19 : (G * G) 9 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_20 : (G * G) 9 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_21 : (G * G) 9 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_22 : (G * G) 9 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GG_9_23 : (G * G) 9 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_0 : (G * L) 8 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_1 : (G * L) 8 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_2 : (G * L) 8 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_3 : (G * L) 8 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_4 : (G * L) 8 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_5 : (G * L) 8 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_6 : (G * L) 8 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_7 : (G * L) 8 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_8 : (G * L) 8 8 = (-1) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_9 : (G * L) 8 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_10 : (G * L) 8 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_11 : (G * L) 8 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_12 : (G * L) 8 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_13 : (G * L) 8 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_14 : (G * L) 8 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_15 : (G * L) 8 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_16 : (G * L) 8 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_17 : (G * L) 8 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_18 : (G * L) 8 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_19 : (G * L) 8 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_20 : (G * L) 8 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_21 : (G * L) 8 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_22 : (G * L) 8 22 = 1 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_8_23 : (G * L) 8 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_0 : (G * L) 9 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_1 : (G * L) 9 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_2 : (G * L) 9 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_3 : (G * L) 9 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_4 : (G * L) 9 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_5 : (G * L) 9 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_6 : (G * L) 9 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_7 : (G * L) 9 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_8 : (G * L) 9 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_9 : (G * L) 9 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_10 : (G * L) 9 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_11 : (G * L) 9 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_12 : (G * L) 9 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_13 : (G * L) 9 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_14 : (G * L) 9 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_15 : (G * L) 9 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_16 : (G * L) 9 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_17 : (G * L) 9 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_18 : (G * L) 9 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_19 : (G * L) 9 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_20 : (G * L) 9 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_21 : (G * L) 9 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_22 : (G * L) 9 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem GL_9_23 : (G * L) 9 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_0 : (L * L) 8 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_1 : (L * L) 8 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_2 : (L * L) 8 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_3 : (L * L) 8 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_4 : (L * L) 8 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_5 : (L * L) 8 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_6 : (L * L) 8 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_7 : (L * L) 8 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_8 : (L * L) 8 8 = (-1) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_9 : (L * L) 8 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_10 : (L * L) 8 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_11 : (L * L) 8 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_12 : (L * L) 8 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_13 : (L * L) 8 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_14 : (L * L) 8 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_15 : (L * L) 8 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_16 : (L * L) 8 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_17 : (L * L) 8 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_18 : (L * L) 8 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_19 : (L * L) 8 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_20 : (L * L) 8 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_21 : (L * L) 8 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_22 : (L * L) 8 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_8_23 : (L * L) 8 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_0 : (L * L) 9 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_1 : (L * L) 9 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_2 : (L * L) 9 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_3 : (L * L) 9 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_4 : (L * L) 9 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_5 : (L * L) 9 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_6 : (L * L) 9 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_7 : (L * L) 9 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_8 : (L * L) 9 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_9 : (L * L) 9 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_10 : (L * L) 9 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_11 : (L * L) 9 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_12 : (L * L) 9 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_13 : (L * L) 9 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_14 : (L * L) 9 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_15 : (L * L) 9 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_16 : (L * L) 9 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_17 : (L * L) 9 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_18 : (L * L) 9 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_19 : (L * L) 9 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_20 : (L * L) 9 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_21 : (L * L) 9 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_22 : (L * L) 9 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem LL_9_23 : (L * L) 9 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_0 : (C4) 8 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_1 : (C4) 8 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_2 : (C4) 8 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_3 : (C4) 8 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_4 : (C4) 8 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_5 : (C4) 8 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_6 : (C4) 8 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_7 : (C4) 8 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_8 : (C4) 8 8 = 2 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_9 : (C4) 8 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_10 : (C4) 8 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_11 : (C4) 8 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_12 : (C4) 8 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_13 : (C4) 8 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_14 : (C4) 8 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_15 : (C4) 8 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_16 : (C4) 8 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_17 : (C4) 8 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_18 : (C4) 8 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_19 : (C4) 8 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_20 : (C4) 8 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_21 : (C4) 8 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_22 : (C4) 8 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_8_23 : (C4) 8 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_0 : (C4) 9 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_1 : (C4) 9 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_2 : (C4) 9 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_3 : (C4) 9 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_4 : (C4) 9 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_5 : (C4) 9 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_6 : (C4) 9 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_7 : (C4) 9 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_8 : (C4) 9 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_9 : (C4) 9 9 = 2 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_10 : (C4) 9 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_11 : (C4) 9 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_12 : (C4) 9 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_13 : (C4) 9 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_14 : (C4) 9 14 = 2 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_15 : (C4) 9 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_16 : (C4) 9 16 = (-2) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_17 : (C4) 9 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_18 : (C4) 9 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_19 : (C4) 9 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_20 : (C4) 9 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_21 : (C4) 9 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_22 : (C4) 9 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C4_9_23 : (C4) 9 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_0 : (C2) 8 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_1 : (C2) 8 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_2 : (C2) 8 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_3 : (C2) 8 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_4 : (C2) 8 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_5 : (C2) 8 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_6 : (C2) 8 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_7 : (C2) 8 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_8 : (C2) 8 8 = 8 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_9 : (C2) 8 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_10 : (C2) 8 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_11 : (C2) 8 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_12 : (C2) 8 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_13 : (C2) 8 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_14 : (C2) 8 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_15 : (C2) 8 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_16 : (C2) 8 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_17 : (C2) 8 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_18 : (C2) 8 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_19 : (C2) 8 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_20 : (C2) 8 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_21 : (C2) 8 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_22 : (C2) 8 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_8_23 : (C2) 8 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_0 : (C2) 9 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_1 : (C2) 9 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_2 : (C2) 9 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_3 : (C2) 9 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_4 : (C2) 9 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_5 : (C2) 9 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_6 : (C2) 9 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_7 : (C2) 9 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_8 : (C2) 9 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_9 : (C2) 9 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_10 : (C2) 9 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_11 : (C2) 9 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_12 : (C2) 9 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_13 : (C2) 9 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_14 : (C2) 9 14 = 8 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_15 : (C2) 9 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_16 : (C2) 9 16 = (-8) := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_17 : (C2) 9 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_18 : (C2) 9 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_19 : (C2) 9 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_20 : (C2) 9 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_21 : (C2) 9 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_22 : (C2) 9 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C2_9_23 : (C2) 9 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_0 : (C1) 8 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_1 : (C1) 8 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_2 : (C1) 8 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_3 : (C1) 8 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_4 : (C1) 8 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_5 : (C1) 8 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_6 : (C1) 8 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_7 : (C1) 8 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_8 : (C1) 8 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_9 : (C1) 8 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_10 : (C1) 8 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_11 : (C1) 8 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_12 : (C1) 8 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_13 : (C1) 8 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_14 : (C1) 8 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_15 : (C1) 8 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_16 : (C1) 8 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_17 : (C1) 8 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_18 : (C1) 8 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_19 : (C1) 8 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_20 : (C1) 8 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_21 : (C1) 8 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_22 : (C1) 8 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_8_23 : (C1) 8 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_0 : (C1) 9 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_1 : (C1) 9 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_2 : (C1) 9 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_3 : (C1) 9 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_4 : (C1) 9 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_5 : (C1) 9 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_6 : (C1) 9 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_7 : (C1) 9 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_8 : (C1) 9 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_9 : (C1) 9 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_10 : (C1) 9 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_11 : (C1) 9 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_12 : (C1) 9 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_13 : (C1) 9 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_14 : (C1) 9 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_15 : (C1) 9 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_16 : (C1) 9 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_17 : (C1) 9 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_18 : (C1) 9 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_19 : (C1) 9 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_20 : (C1) 9 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_21 : (C1) 9 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_22 : (C1) 9 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C1_9_23 : (C1) 9 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_0 : (C0) 8 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_1 : (C0) 8 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_2 : (C0) 8 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_3 : (C0) 8 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_4 : (C0) 8 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_5 : (C0) 8 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_6 : (C0) 8 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_7 : (C0) 8 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_8 : (C0) 8 8 = 16 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_9 : (C0) 8 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_10 : (C0) 8 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_11 : (C0) 8 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_12 : (C0) 8 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_13 : (C0) 8 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_14 : (C0) 8 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_15 : (C0) 8 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_16 : (C0) 8 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_17 : (C0) 8 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_18 : (C0) 8 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_19 : (C0) 8 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_20 : (C0) 8 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_21 : (C0) 8 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_22 : (C0) 8 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_8_23 : (C0) 8 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_0 : (C0) 9 0 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_1 : (C0) 9 1 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_2 : (C0) 9 2 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_3 : (C0) 9 3 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_4 : (C0) 9 4 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_5 : (C0) 9 5 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_6 : (C0) 9 6 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_7 : (C0) 9 7 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_8 : (C0) 9 8 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_9 : (C0) 9 9 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_10 : (C0) 9 10 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_11 : (C0) 9 11 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_12 : (C0) 9 12 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_13 : (C0) 9 13 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_14 : (C0) 9 14 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_15 : (C0) 9 15 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_16 : (C0) 9 16 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_17 : (C0) 9 17 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_18 : (C0) 9 18 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_19 : (C0) 9 19 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_20 : (C0) 9 20 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_21 : (C0) 9 21 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_22 : (C0) 9 22 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num

theorem C0_9_23 : (C0) 9 23 = 0 := by
  simp only [C4, C2, C1, C0, T, Tx, Tt, G, L, X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, j_literal, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.coe_ofNat_eq_mod]
  <;> simp +decide
  <;> norm_num
end CPhysLow074Mode3Rows08_09Clearing240
