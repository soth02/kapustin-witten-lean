import CPhysUnit557RawResidualExpansion240

import CPhysMeridianQuarticNormalForm237

import Mathlib.Tactic.FinCases

set_option autoImplicit false

open KWCPhys363 KWCPhysFrame007

open scoped Matrix BigOperators

namespace CPhysUnit557Rows08_09Clearing272

noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf

noncomputable def Tt : Mat24 := kr Kmat2 adT

theorem val24_0 : (0 : Fin 24).val = 0 := rfl

theorem val24_1 : (1 : Fin 24).val = 1 := rfl

theorem val24_2 : (2 : Fin 24).val = 2 := rfl

theorem val24_3 : (3 : Fin 24).val = 3 := rfl

theorem val24_4 : (4 : Fin 24).val = 4 := rfl

theorem val24_5 : (5 : Fin 24).val = 5 := rfl

theorem val24_6 : (6 : Fin 24).val = 6 := rfl

theorem val24_7 : (7 : Fin 24).val = 7 := rfl

theorem val24_8 : (8 : Fin 24).val = 8 := rfl

theorem val24_9 : (9 : Fin 24).val = 9 := rfl

theorem val24_10 : (10 : Fin 24).val = 10 := rfl

theorem val24_11 : (11 : Fin 24).val = 11 := rfl

theorem val24_12 : (12 : Fin 24).val = 12 := rfl

theorem val24_13 : (13 : Fin 24).val = 13 := rfl

theorem val24_14 : (14 : Fin 24).val = 14 := rfl

theorem val24_15 : (15 : Fin 24).val = 15 := rfl

theorem val24_16 : (16 : Fin 24).val = 16 := rfl

theorem val24_17 : (17 : Fin 24).val = 17 := rfl

theorem val24_18 : (18 : Fin 24).val = 18 := rfl

theorem val24_19 : (19 : Fin 24).val = 19 := rfl

theorem val24_20 : (20 : Fin 24).val = 20 := rfl

theorem val24_21 : (21 : Fin 24).val = 21 := rfl

theorem val24_22 : (22 : Fin 24).val = 22 := rfl

theorem val24_23 : (23 : Fin 24).val = 23 := rfl

theorem val8_0 : (0 : Fin 8).val = 0 := rfl

theorem val8_1 : (1 : Fin 8).val = 1 := rfl

theorem val8_2 : (2 : Fin 8).val = 2 := rfl

theorem val8_3 : (3 : Fin 8).val = 3 := rfl

theorem val8_4 : (4 : Fin 8).val = 4 := rfl

theorem val8_5 : (5 : Fin 8).val = 5 := rfl

theorem val8_6 : (6 : Fin 8).val = 6 := rfl

theorem val8_7 : (7 : Fin 8).val = 7 := rfl

noncomputable def T : Mat24 := Tx + Tt

noncomputable def TT : Mat24 := T * T

noncomputable def C4 : Mat24 := T + TT

noncomputable def TTt : Mat24 := T * Tt

noncomputable def TtT : Mat24 := Tt * T

noncomputable def TTtPlus : Mat24 := TTt + TtT

noncomputable def fourTx : Mat24 := (4 : ℝ) • Tx

noncomputable def fourTTtPlus : Mat24 := (4 : ℝ) • TTtPlus

noncomputable def C2 : Mat24 := fourTx + fourTTtPlus

noncomputable def YL : Mat24 := Y * L

noncomputable def XTx : Mat24 := X * Tx

noncomputable def XTt : Mat24 := X * Tt

noncomputable def LTx : Mat24 := L * Tx

noncomputable def TxL : Mat24 := Tx * L

noncomputable def negTxL : Mat24 := (-1 : ℝ) • TxL

noncomputable def comm : Mat24 := LTx + negTxL

noncomputable def Ycomm : Mat24 := Y * comm

noncomputable def c1a : Mat24 := ((-16 / 3 : ℝ) : ℝ) • YL

noncomputable def c1b : Mat24 := ((8 / 3 : ℝ) : ℝ) • XTx

noncomputable def c1c : Mat24 := ((-16 / 3 : ℝ) : ℝ) • XTt

noncomputable def c1d : Mat24 := ((8 / 3 : ℝ) : ℝ) • Ycomm

noncomputable def c1ab : Mat24 := c1a + c1b

noncomputable def c1abc : Mat24 := c1ab + c1c

noncomputable def C1 : Mat24 := c1abc + c1d

noncomputable def XY : Mat24 := X * Y

noncomputable def XYL : Mat24 := XY * L

noncomputable def TtTt : Mat24 := Tt * Tt

noncomputable def c0a : Mat24 := ((16 / 3 : ℝ) : ℝ) • Tt

noncomputable def c0b : Mat24 := ((-16 / 3 : ℝ) : ℝ) • XYL

noncomputable def c0c : Mat24 := (16 : ℝ) • TtTt

noncomputable def c0ab : Mat24 := c0a + c0b

noncomputable def C0 : Mat24 := c0ab + c0c

noncomputable def GG : Mat24 := G * G

noncomputable def GL : Mat24 := G * L

noncomputable def LL : Mat24 := L * L

theorem G_row_8 (j : Fin 24) : G 8 j = (if j = 7 then 1 else 0) + (if j = 23 then 1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_9 (j : Fin 24) : G 9 j = (if j = 18 then -1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_8 (j : Fin 24) : L 8 j = (if j = 7 then 1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_9 (j : Fin 24) : L 9 j = 0 := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_7 (j : Fin 24) : G 7 j = (if j = 8 then -1 else 0) + (if j = 22 then 1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_23 (j : Fin 24) : G 23 j = (if j = 8 then -1 else 0) + (if j = 22 then 1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem GG_row_8 (j : Fin 24) : GG 8 j = (if j = 8 then -2 else 0) + (if j = 22 then 2 else 0) := by

  simp only [GG, Matrix.mul_apply, G_row_8]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [G_row_7, G_row_23]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_18 (j : Fin 24) : G 18 j = (if j = 9 then 1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem GG_row_9 (j : Fin 24) : GG 9 j = (if j = 9 then -1 else 0) := by

  simp only [GG, Matrix.mul_apply, G_row_9]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [G_row_18]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_7 (j : Fin 24) : L 7 j = (if j = 8 then -1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_23 (j : Fin 24) : L 23 j = (if j = 22 then 1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem GL_row_8 (j : Fin 24) : GL 8 j = (if j = 8 then -1 else 0) + (if j = 22 then 1 else 0) := by

  simp only [GL, Matrix.mul_apply, G_row_8]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [L_row_7, L_row_23]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_18 (j : Fin 24) : L 18 j = 0 := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem GL_row_9 (j : Fin 24) : GL 9 j = 0 := by

  simp only [GL, Matrix.mul_apply, G_row_9]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [L_row_18]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem LL_row_8 (j : Fin 24) : LL 8 j = (if j = 8 then -1 else 0) := by

  simp only [LL, Matrix.mul_apply, L_row_8]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [L_row_7]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem LL_row_9 (j : Fin 24) : LL 9 j = 0 := by

  simp only [LL, Matrix.mul_apply, L_row_9]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_8 (j : Fin 24) : Tx 8 j = (if j = 3 then 1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tt_row_8 (j : Fin 24) : Tt 8 j = (if j = 22 then 1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem T_row_8 (j : Fin 24) : T 8 j = (if j = 3 then 1 else 0) + (if j = 22 then 1 else 0) := by

  simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_8, Tt_row_8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_3 (j : Fin 24) : Tx 3 j = (if j = 8 then 1 else 0) + (if j = 22 then -1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tt_row_3 (j : Fin 24) : Tt 3 j = 0 := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem T_row_3 (j : Fin 24) : T 3 j = (if j = 8 then 1 else 0) + (if j = 22 then -1 else 0) := by

  simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_3, Tt_row_3]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_22 (j : Fin 24) : Tx 22 j = (if j = 3 then -1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tt_row_22 (j : Fin 24) : Tt 22 j = (if j = 8 then 1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem T_row_22 (j : Fin 24) : T 22 j = (if j = 3 then -1 else 0) + (if j = 8 then 1 else 0) := by

  simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_22, Tt_row_22]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TT_row_8 (j : Fin 24) : TT 8 j = (if j = 3 then -1 else 0) + (if j = 8 then 2 else 0) + (if j = 22 then -1 else 0) := by

  simp only [TT, Matrix.mul_apply, T_row_8]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [T_row_3, T_row_22]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C4_row_8 (j : Fin 24) : C4 8 j = (if j = 8 then 2 else 0) := by

  simp only [C4, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, T_row_8, TT_row_8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_9 (j : Fin 24) : Tx 9 j = (if j = 14 then 1 else 0) + (if j = 16 then -1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tt_row_9 (j : Fin 24) : Tt 9 j = 0 := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem T_row_9 (j : Fin 24) : T 9 j = (if j = 14 then 1 else 0) + (if j = 16 then -1 else 0) := by

  simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_9, Tt_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_14 (j : Fin 24) : Tx 14 j = (if j = 9 then 1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tt_row_14 (j : Fin 24) : Tt 14 j = (if j = 16 then -1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem T_row_14 (j : Fin 24) : T 14 j = (if j = 9 then 1 else 0) + (if j = 16 then -1 else 0) := by

  simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_14, Tt_row_14]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_16 (j : Fin 24) : Tx 16 j = (if j = 9 then -1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tt_row_16 (j : Fin 24) : Tt 16 j = (if j = 14 then -1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem T_row_16 (j : Fin 24) : T 16 j = (if j = 9 then -1 else 0) + (if j = 14 then -1 else 0) := by

  simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_16, Tt_row_16]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TT_row_9 (j : Fin 24) : TT 9 j = (if j = 9 then 2 else 0) + (if j = 14 then 1 else 0) + (if j = 16 then -1 else 0) := by

  simp only [TT, Matrix.mul_apply, T_row_9]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [T_row_14, T_row_16]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C4_row_9 (j : Fin 24) : C4 9 j = (if j = 9 then 2 else 0) + (if j = 14 then 2 else 0) + (if j = 16 then -2 else 0) := by

  simp only [C4, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, T_row_9, TT_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem fourTx_row_8 (j : Fin 24) : fourTx 8 j = (if j = 3 then 4 else 0) := by

  simp only [fourTx, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TTt_row_8 (j : Fin 24) : TTt 8 j = (if j = 8 then 1 else 0) := by

  simp only [TTt, Matrix.mul_apply, T_row_8]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [Tt_row_3, Tt_row_22]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TtT_row_8 (j : Fin 24) : TtT 8 j = (if j = 3 then -1 else 0) + (if j = 8 then 1 else 0) := by

  simp only [TtT, Matrix.mul_apply, Tt_row_8]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [T_row_22]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TTtPlus_row_8 (j : Fin 24) : TTtPlus 8 j = (if j = 3 then -1 else 0) + (if j = 8 then 2 else 0) := by

  simp only [TTtPlus, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TTt_row_8, TtT_row_8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem fourTTtPlus_row_8 (j : Fin 24) : fourTTtPlus 8 j = (if j = 3 then -4 else 0) + (if j = 8 then 8 else 0) := by

  simp only [fourTTtPlus, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TTtPlus_row_8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C2_row_8 (j : Fin 24) : C2 8 j = (if j = 8 then 8 else 0) := by

  simp only [C2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, fourTx_row_8, fourTTtPlus_row_8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem fourTx_row_9 (j : Fin 24) : fourTx 9 j = (if j = 14 then 4 else 0) + (if j = 16 then -4 else 0) := by

  simp only [fourTx, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TTt_row_9 (j : Fin 24) : TTt 9 j = (if j = 14 then 1 else 0) + (if j = 16 then -1 else 0) := by

  simp only [TTt, Matrix.mul_apply, T_row_9]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [Tt_row_14, Tt_row_16]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TtT_row_9 (j : Fin 24) : TtT 9 j = 0 := by

  simp only [TtT, Matrix.mul_apply, Tt_row_9]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TTtPlus_row_9 (j : Fin 24) : TTtPlus 9 j = (if j = 14 then 1 else 0) + (if j = 16 then -1 else 0) := by

  simp only [TTtPlus, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TTt_row_9, TtT_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem fourTTtPlus_row_9 (j : Fin 24) : fourTTtPlus 9 j = (if j = 14 then 4 else 0) + (if j = 16 then -4 else 0) := by

  simp only [fourTTtPlus, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TTtPlus_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C2_row_9 (j : Fin 24) : C2 9 j = (if j = 14 then 8 else 0) + (if j = 16 then -8 else 0) := by

  simp only [C2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, fourTx_row_9, fourTTtPlus_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Y_row_8 (j : Fin 24) : Y 8 j = (if j = 14 then 1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_14 (j : Fin 24) : L 14 j = (if j = 13 then 1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem YL_row_8 (j : Fin 24) : YL 8 j = (if j = 13 then 1 else 0) := by

  simp only [YL, Matrix.mul_apply, Y_row_8]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [L_row_14]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1a_row_8 (j : Fin 24) : c1a 8 j = (if j = 13 then (-16 / 3 : ℝ) else 0) := by

  simp only [c1a, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, YL_row_8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem X_row_8 (j : Fin 24) : X 8 j = (if j = 17 then -1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_17 (j : Fin 24) : Tx 17 j = (if j = 18 then 1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XTx_row_8 (j : Fin 24) : XTx 8 j = (if j = 18 then -1 else 0) := by

  simp only [XTx, Matrix.mul_apply, X_row_8]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [Tx_row_17]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1b_row_8 (j : Fin 24) : c1b 8 j = (if j = 18 then (-8 / 3 : ℝ) else 0) := by

  simp only [c1b, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, XTx_row_8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1ab_row_8 (j : Fin 24) : c1ab 8 j = (if j = 13 then (-16 / 3 : ℝ) else 0) + (if j = 18 then (-8 / 3 : ℝ) else 0) := by

  simp only [c1ab, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c1a_row_8, c1b_row_8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tt_row_17 (j : Fin 24) : Tt 17 j = (if j = 13 then 1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XTt_row_8 (j : Fin 24) : XTt 8 j = (if j = 13 then -1 else 0) := by

  simp only [XTt, Matrix.mul_apply, X_row_8]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [Tt_row_17]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1c_row_8 (j : Fin 24) : c1c 8 j = (if j = 13 then (16 / 3 : ℝ) else 0) := by

  simp only [c1c, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, XTt_row_8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1abc_row_8 (j : Fin 24) : c1abc 8 j = (if j = 18 then (-8 / 3 : ℝ) else 0) := by

  simp only [c1abc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c1ab_row_8, c1c_row_8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_13 (j : Fin 24) : Tx 13 j = (if j = 18 then 1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem LTx_row_14 (j : Fin 24) : LTx 14 j = (if j = 18 then 1 else 0) := by

  simp only [LTx, Matrix.mul_apply, L_row_14]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [Tx_row_13]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TxL_row_14 (j : Fin 24) : TxL 14 j = 0 := by

  simp only [TxL, Matrix.mul_apply, Tx_row_14]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [L_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem negTxL_row_14 (j : Fin 24) : negTxL 14 j = 0 := by

  simp only [negTxL, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TxL_row_14]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem comm_row_14 (j : Fin 24) : comm 14 j = (if j = 18 then 1 else 0) := by

  simp only [comm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, LTx_row_14, negTxL_row_14]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Ycomm_row_8 (j : Fin 24) : Ycomm 8 j = (if j = 18 then 1 else 0) := by

  simp only [Ycomm, Matrix.mul_apply, Y_row_8]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [comm_row_14]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1d_row_8 (j : Fin 24) : c1d 8 j = (if j = 18 then (8 / 3 : ℝ) else 0) := by

  simp only [c1d, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Ycomm_row_8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C1_row_8 (j : Fin 24) : C1 8 j = 0 := by

  simp only [C1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c1abc_row_8, c1d_row_8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Y_row_9 (j : Fin 24) : Y 9 j = (if j = 3 then 1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_3 (j : Fin 24) : L 3 j = 0 := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem YL_row_9 (j : Fin 24) : YL 9 j = 0 := by

  simp only [YL, Matrix.mul_apply, Y_row_9]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [L_row_3]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1a_row_9 (j : Fin 24) : c1a 9 j = 0 := by

  simp only [c1a, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, YL_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem X_row_9 (j : Fin 24) : X 9 j = (if j = 0 then 1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_0 (j : Fin 24) : Tx 0 j = (if j = 7 then 1 else 0) + (if j = 23 then 1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XTx_row_9 (j : Fin 24) : XTx 9 j = (if j = 7 then 1 else 0) + (if j = 23 then 1 else 0) := by

  simp only [XTx, Matrix.mul_apply, X_row_9]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [Tx_row_0]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1b_row_9 (j : Fin 24) : c1b 9 j = (if j = 7 then (8 / 3 : ℝ) else 0) + (if j = 23 then (8 / 3 : ℝ) else 0) := by

  simp only [c1b, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, XTx_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1ab_row_9 (j : Fin 24) : c1ab 9 j = (if j = 7 then (8 / 3 : ℝ) else 0) + (if j = 23 then (8 / 3 : ℝ) else 0) := by

  simp only [c1ab, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c1a_row_9, c1b_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tt_row_0 (j : Fin 24) : Tt 0 j = 0 := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XTt_row_9 (j : Fin 24) : XTt 9 j = 0 := by

  simp only [XTt, Matrix.mul_apply, X_row_9]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [Tt_row_0]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1c_row_9 (j : Fin 24) : c1c 9 j = 0 := by

  simp only [c1c, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, XTt_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1abc_row_9 (j : Fin 24) : c1abc 9 j = (if j = 7 then (8 / 3 : ℝ) else 0) + (if j = 23 then (8 / 3 : ℝ) else 0) := by

  simp only [c1abc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c1ab_row_9, c1c_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem LTx_row_3 (j : Fin 24) : LTx 3 j = 0 := by

  simp only [LTx, Matrix.mul_apply, L_row_3]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_22 (j : Fin 24) : L 22 j = (if j = 23 then -1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TxL_row_3 (j : Fin 24) : TxL 3 j = (if j = 7 then 1 else 0) + (if j = 23 then 1 else 0) := by

  simp only [TxL, Matrix.mul_apply, Tx_row_3]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [L_row_8, L_row_22]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem negTxL_row_3 (j : Fin 24) : negTxL 3 j = (if j = 7 then -1 else 0) + (if j = 23 then -1 else 0) := by

  simp only [negTxL, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TxL_row_3]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem comm_row_3 (j : Fin 24) : comm 3 j = (if j = 7 then -1 else 0) + (if j = 23 then -1 else 0) := by

  simp only [comm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, LTx_row_3, negTxL_row_3]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Ycomm_row_9 (j : Fin 24) : Ycomm 9 j = (if j = 7 then -1 else 0) + (if j = 23 then -1 else 0) := by

  simp only [Ycomm, Matrix.mul_apply, Y_row_9]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [comm_row_3]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1d_row_9 (j : Fin 24) : c1d 9 j = (if j = 7 then (-8 / 3 : ℝ) else 0) + (if j = 23 then (-8 / 3 : ℝ) else 0) := by

  simp only [c1d, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Ycomm_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C1_row_9 (j : Fin 24) : C1 9 j = 0 := by

  simp only [C1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c1abc_row_9, c1d_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0a_row_8 (j : Fin 24) : c0a 8 j = (if j = 22 then (16 / 3 : ℝ) else 0) := by

  simp only [c0a, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tt_row_8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Y_row_17 (j : Fin 24) : Y 17 j = (if j = 23 then -1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XY_row_8 (j : Fin 24) : XY 8 j = (if j = 23 then 1 else 0) := by

  simp only [XY, Matrix.mul_apply, X_row_8]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [Y_row_17]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XYL_row_8 (j : Fin 24) : XYL 8 j = (if j = 22 then 1 else 0) := by

  simp only [XYL, Matrix.mul_apply, XY_row_8]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [L_row_23]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0b_row_8 (j : Fin 24) : c0b 8 j = (if j = 22 then (-16 / 3 : ℝ) else 0) := by

  simp only [c0b, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, XYL_row_8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0ab_row_8 (j : Fin 24) : c0ab 8 j = 0 := by

  simp only [c0ab, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c0a_row_8, c0b_row_8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TtTt_row_8 (j : Fin 24) : TtTt 8 j = (if j = 8 then 1 else 0) := by

  simp only [TtTt, Matrix.mul_apply, Tt_row_8]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [Tt_row_22]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0c_row_8 (j : Fin 24) : c0c 8 j = (if j = 8 then 16 else 0) := by

  simp only [c0c, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TtTt_row_8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C0_row_8 (j : Fin 24) : C0 8 j = (if j = 8 then 16 else 0) := by

  simp only [C0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c0ab_row_8, c0c_row_8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0a_row_9 (j : Fin 24) : c0a 9 j = 0 := by

  simp only [c0a, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tt_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Y_row_0 (j : Fin 24) : Y 0 j = (if j = 18 then -1 else 0) := by

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XY_row_9 (j : Fin 24) : XY 9 j = (if j = 18 then -1 else 0) := by

  simp only [XY, Matrix.mul_apply, X_row_9]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [Y_row_0]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XYL_row_9 (j : Fin 24) : XYL 9 j = 0 := by

  simp only [XYL, Matrix.mul_apply, XY_row_9]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  simp only [L_row_18]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0b_row_9 (j : Fin 24) : c0b 9 j = 0 := by

  simp only [c0b, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, XYL_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0ab_row_9 (j : Fin 24) : c0ab 9 j = 0 := by

  simp only [c0ab, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c0a_row_9, c0b_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TtTt_row_9 (j : Fin 24) : TtTt 9 j = 0 := by

  simp only [TtTt, Matrix.mul_apply, Tt_row_9]

  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0c_row_9 (j : Fin 24) : c0c 9 j = 0 := by

  simp only [c0c, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TtTt_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C0_row_9 (j : Fin 24) : C0 9 j = 0 := by

  simp only [C0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c0ab_row_9, c0c_row_9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_0 (j : Fin 24) : G 0 j = 0 := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_1 (j : Fin 24) : G 1 j = (if j = 2 then -1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_2 (j : Fin 24) : G 2 j = (if j = 1 then 1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_3 (j : Fin 24) : G 3 j = 0 := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_4 (j : Fin 24) : G 4 j = (if j = 5 then -1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_5 (j : Fin 24) : G 5 j = (if j = 4 then 1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_6 (j : Fin 24) : G 6 j = (if j = 21 then 1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_10 (j : Fin 24) : G 10 j = (if j = 11 then -1 else 0) + (if j = 19 then -1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_11 (j : Fin 24) : G 11 j = (if j = 10 then 1 else 0) + (if j = 20 then -1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_12 (j : Fin 24) : G 12 j = 0 := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_13 (j : Fin 24) : G 13 j = (if j = 14 then -1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_14 (j : Fin 24) : G 14 j = (if j = 13 then 1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_15 (j : Fin 24) : G 15 j = 0 := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_16 (j : Fin 24) : G 16 j = (if j = 17 then -1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_17 (j : Fin 24) : G 17 j = (if j = 16 then 1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_19 (j : Fin 24) : G 19 j = (if j = 10 then 1 else 0) + (if j = 20 then -1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_20 (j : Fin 24) : G 20 j = (if j = 11 then 1 else 0) + (if j = 19 then 1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_21 (j : Fin 24) : G 21 j = (if j = 6 then -1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_22 (j : Fin 24) : G 22 j = (if j = 7 then -1 else 0) + (if j = 23 then -1 else 0) := by

  simp only [G, CPhysUnitLambda145.j_table]

  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem N_normal (h r : ℝ) : ZPN209.litN h r = r ^ 4 • C4 + (r ^ 2 * h ^ 2) • C2 + (r * h ^ 3) • C1 + h ^ 4 • C0 := by
  rw [CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form]
  dsimp only [C4, TT, C2, fourTx, fourTTtPlus, TTtPlus, TTt, TtT, C1, c1ab, c1abc, c1a, c1b, c1c, c1d, YL, XTx, XTt, Ycomm, comm, negTxL, LTx, TxL, C0, c0ab, c0a, c0b, c0c, XYL, XY, TtTt, Tx, Tt, T]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_sub]
  module

theorem N_row_8 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 8 j = (r ^ 4) * ((if j = 8 then 2 else 0)) + (r ^ 2 * h ^ 2) * ((if j = 8 then 8 else 0)) + (r * h ^ 3) * (0) + (h ^ 4) * ((if j = 8 then 16 else 0)) := by
  rw [N_normal]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, C4_row_8, C2_row_8, C1_row_8, C0_row_8]

theorem N_row_9 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 9 j = (r ^ 4) * ((if j = 9 then 2 else 0) + (if j = 14 then 2 else 0) + (if j = 16 then -2 else 0)) + (r ^ 2 * h ^ 2) * ((if j = 14 then 8 else 0) + (if j = 16 then -8 else 0)) + (r * h ^ 3) * (0) + (h ^ 4) * (0) := by
  rw [N_normal]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, C4_row_9, C2_row_9, C1_row_9, C0_row_9]

end CPhysUnit557Rows08_09Clearing272
