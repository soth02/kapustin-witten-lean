import CPhysUnit557RawResidualExpansion240

import CPhysMeridianQuarticNormalForm237

import Mathlib.Tactic.FinCases

set_option autoImplicit false

open KWCPhys363 KWCPhysFrame007

open scoped Matrix BigOperators

namespace CPhysUnit557Rows20_21Clearing272
open CPhysOutputHermitianSymmetries134 (lift)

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


theorem G_row_6 (j : Fin 24) : G 6 j = (if j = 21 then 1 else 0) := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_6 (j : Fin 24) : L 6 j = 0 := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_21 (j : Fin 24) : G 21 j = (if j = 6 then -1 else 0) := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem GG_row_6 (j : Fin 24) : GG 6 j = (if j = 6 then -1 else 0) := by
  simp only [GG, Matrix.mul_apply, G_row_6]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_21 (j : Fin 24) : L 21 j = 0 := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem GL_row_6 (j : Fin 24) : GL 6 j = 0 := by
  simp only [GL, Matrix.mul_apply, G_row_6]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [L_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem LL_row_6 (j : Fin 24) : LL 6 j = 0 := by
  simp only [LL, Matrix.mul_apply, L_row_6]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_6 (j : Fin 24) : Tx 6 j = (if j = 1 then -1 else 0) + (if j = 5 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tt_row_6 (j : Fin 24) : Tt 6 j = 0 := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem T_row_6 (j : Fin 24) : T 6 j = (if j = 1 then -1 else 0) + (if j = 5 then -1 else 0) := by
  simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_6, Tt_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_1 (j : Fin 24) : Tx 1 j = (if j = 6 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tt_row_1 (j : Fin 24) : Tt 1 j = (if j = 5 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem T_row_1 (j : Fin 24) : T 1 j = (if j = 5 then -1 else 0) + (if j = 6 then -1 else 0) := by
  simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_1, Tt_row_1]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_5 (j : Fin 24) : Tx 5 j = (if j = 6 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tt_row_5 (j : Fin 24) : Tt 5 j = (if j = 1 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem T_row_5 (j : Fin 24) : T 5 j = (if j = 1 then -1 else 0) + (if j = 6 then -1 else 0) := by
  simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_5, Tt_row_5]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TT_row_6 (j : Fin 24) : TT 6 j = (if j = 1 then 1 else 0) + (if j = 5 then 1 else 0) + (if j = 6 then 2 else 0) := by
  simp only [TT, Matrix.mul_apply, T_row_6]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [T_row_1, T_row_5]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C4_row_6 (j : Fin 24) : C4 6 j = (if j = 6 then 2 else 0) := by
  simp only [C4, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, T_row_6, TT_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem fourTx_row_6 (j : Fin 24) : fourTx 6 j = (if j = 1 then -4 else 0) + (if j = 5 then -4 else 0) := by
  simp only [fourTx, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TTt_row_6 (j : Fin 24) : TTt 6 j = (if j = 1 then 1 else 0) + (if j = 5 then 1 else 0) := by
  simp only [TTt, Matrix.mul_apply, T_row_6]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Tt_row_1, Tt_row_5]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TtT_row_6 (j : Fin 24) : TtT 6 j = 0 := by
  simp only [TtT, Matrix.mul_apply, Tt_row_6]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TTtPlus_row_6 (j : Fin 24) : TTtPlus 6 j = (if j = 1 then 1 else 0) + (if j = 5 then 1 else 0) := by
  simp only [TTtPlus, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TTt_row_6, TtT_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem fourTTtPlus_row_6 (j : Fin 24) : fourTTtPlus 6 j = (if j = 1 then 4 else 0) + (if j = 5 then 4 else 0) := by
  simp only [fourTTtPlus, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TTtPlus_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C2_row_6 (j : Fin 24) : C2 6 j = 0 := by
  simp only [C2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, fourTx_row_6, fourTTtPlus_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Y_row_6 (j : Fin 24) : Y 6 j = (if j = 12 then 1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_12 (j : Fin 24) : L 12 j = 0 := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem YL_row_6 (j : Fin 24) : YL 6 j = 0 := by
  simp only [YL, Matrix.mul_apply, Y_row_6]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [L_row_12]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1a_row_6 (j : Fin 24) : c1a 6 j = 0 := by
  simp only [c1a, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, YL_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem X_row_6 (j : Fin 24) : X 6 j = (if j = 15 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_15 (j : Fin 24) : Tx 15 j = (if j = 10 then 1 else 0) + (if j = 20 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XTx_row_6 (j : Fin 24) : XTx 6 j = (if j = 10 then -1 else 0) + (if j = 20 then 1 else 0) := by
  simp only [XTx, Matrix.mul_apply, X_row_6]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Tx_row_15]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1b_row_6 (j : Fin 24) : c1b 6 j = (if j = 10 then (-8 / 3 : ℝ) else 0) + (if j = 20 then (8 / 3 : ℝ) else 0) := by
  simp only [c1b, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, XTx_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1ab_row_6 (j : Fin 24) : c1ab 6 j = (if j = 10 then (-8 / 3 : ℝ) else 0) + (if j = 20 then (8 / 3 : ℝ) else 0) := by
  simp only [c1ab, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c1a_row_6, c1b_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tt_row_15 (j : Fin 24) : Tt 15 j = 0 := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XTt_row_6 (j : Fin 24) : XTt 6 j = 0 := by
  simp only [XTt, Matrix.mul_apply, X_row_6]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Tt_row_15]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1c_row_6 (j : Fin 24) : c1c 6 j = 0 := by
  simp only [c1c, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, XTt_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1abc_row_6 (j : Fin 24) : c1abc 6 j = (if j = 10 then (-8 / 3 : ℝ) else 0) + (if j = 20 then (8 / 3 : ℝ) else 0) := by
  simp only [c1abc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c1ab_row_6, c1c_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem LTx_row_12 (j : Fin 24) : LTx 12 j = 0 := by
  simp only [LTx, Matrix.mul_apply, L_row_12]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_12 (j : Fin 24) : Tx 12 j = (if j = 11 then -1 else 0) + (if j = 19 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_11 (j : Fin 24) : L 11 j = (if j = 10 then 1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_19 (j : Fin 24) : L 19 j = (if j = 20 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TxL_row_12 (j : Fin 24) : TxL 12 j = (if j = 10 then -1 else 0) + (if j = 20 then 1 else 0) := by
  simp only [TxL, Matrix.mul_apply, Tx_row_12]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [L_row_11, L_row_19]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem negTxL_row_12 (j : Fin 24) : negTxL 12 j = (if j = 10 then 1 else 0) + (if j = 20 then -1 else 0) := by
  simp only [negTxL, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TxL_row_12]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem comm_row_12 (j : Fin 24) : comm 12 j = (if j = 10 then 1 else 0) + (if j = 20 then -1 else 0) := by
  simp only [comm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, LTx_row_12, negTxL_row_12]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Ycomm_row_6 (j : Fin 24) : Ycomm 6 j = (if j = 10 then 1 else 0) + (if j = 20 then -1 else 0) := by
  simp only [Ycomm, Matrix.mul_apply, Y_row_6]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [comm_row_12]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1d_row_6 (j : Fin 24) : c1d 6 j = (if j = 10 then (8 / 3 : ℝ) else 0) + (if j = 20 then (-8 / 3 : ℝ) else 0) := by
  simp only [c1d, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Ycomm_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C1_row_6 (j : Fin 24) : C1 6 j = 0 := by
  simp only [C1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c1abc_row_6, c1d_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0a_row_6 (j : Fin 24) : c0a 6 j = 0 := by
  simp only [c0a, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tt_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Y_row_15 (j : Fin 24) : Y 15 j = (if j = 21 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XY_row_6 (j : Fin 24) : XY 6 j = (if j = 21 then 1 else 0) := by
  simp only [XY, Matrix.mul_apply, X_row_6]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Y_row_15]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XYL_row_6 (j : Fin 24) : XYL 6 j = 0 := by
  simp only [XYL, Matrix.mul_apply, XY_row_6]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [L_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0b_row_6 (j : Fin 24) : c0b 6 j = 0 := by
  simp only [c0b, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, XYL_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0ab_row_6 (j : Fin 24) : c0ab 6 j = 0 := by
  simp only [c0ab, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c0a_row_6, c0b_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TtTt_row_6 (j : Fin 24) : TtTt 6 j = 0 := by
  simp only [TtTt, Matrix.mul_apply, Tt_row_6]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0c_row_6 (j : Fin 24) : c0c 6 j = 0 := by
  simp only [c0c, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TtTt_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C0_row_6 (j : Fin 24) : C0 6 j = 0 := by
  simp only [C0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c0ab_row_6, c0c_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_20 (j : Fin 24) : G 20 j = (if j = 11 then 1 else 0) + (if j = 19 then 1 else 0) := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_20 (j : Fin 24) : L 20 j = (if j = 19 then 1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_11 (j : Fin 24) : G 11 j = (if j = 10 then 1 else 0) + (if j = 20 then -1 else 0) := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_19 (j : Fin 24) : G 19 j = (if j = 10 then 1 else 0) + (if j = 20 then -1 else 0) := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem GG_row_20 (j : Fin 24) : GG 20 j = (if j = 10 then 2 else 0) + (if j = 20 then -2 else 0) := by
  simp only [GG, Matrix.mul_apply, G_row_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_11, G_row_19]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem GL_row_20 (j : Fin 24) : GL 20 j = (if j = 10 then 1 else 0) + (if j = 20 then -1 else 0) := by
  simp only [GL, Matrix.mul_apply, G_row_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [L_row_11, L_row_19]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem LL_row_20 (j : Fin 24) : LL 20 j = (if j = 20 then -1 else 0) := by
  simp only [LL, Matrix.mul_apply, L_row_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [L_row_19]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_20 (j : Fin 24) : Tx 20 j = (if j = 15 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tt_row_20 (j : Fin 24) : Tt 20 j = (if j = 10 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem T_row_20 (j : Fin 24) : T 20 j = (if j = 10 then -1 else 0) + (if j = 15 then -1 else 0) := by
  simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_20, Tt_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_10 (j : Fin 24) : Tx 10 j = (if j = 15 then 1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tt_row_10 (j : Fin 24) : Tt 10 j = (if j = 20 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem T_row_10 (j : Fin 24) : T 10 j = (if j = 15 then 1 else 0) + (if j = 20 then -1 else 0) := by
  simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_10, Tt_row_10]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem T_row_15 (j : Fin 24) : T 15 j = (if j = 10 then 1 else 0) + (if j = 20 then -1 else 0) := by
  simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_15, Tt_row_15]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TT_row_20 (j : Fin 24) : TT 20 j = (if j = 10 then -1 else 0) + (if j = 15 then -1 else 0) + (if j = 20 then 2 else 0) := by
  simp only [TT, Matrix.mul_apply, T_row_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [T_row_10, T_row_15]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C4_row_20 (j : Fin 24) : C4 20 j = (if j = 10 then -2 else 0) + (if j = 15 then -2 else 0) + (if j = 20 then 2 else 0) := by
  simp only [C4, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, T_row_20, TT_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem fourTx_row_20 (j : Fin 24) : fourTx 20 j = (if j = 15 then -4 else 0) := by
  simp only [fourTx, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TTt_row_20 (j : Fin 24) : TTt 20 j = (if j = 20 then 1 else 0) := by
  simp only [TTt, Matrix.mul_apply, T_row_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Tt_row_10, Tt_row_15]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TtT_row_20 (j : Fin 24) : TtT 20 j = (if j = 15 then -1 else 0) + (if j = 20 then 1 else 0) := by
  simp only [TtT, Matrix.mul_apply, Tt_row_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [T_row_10]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TTtPlus_row_20 (j : Fin 24) : TTtPlus 20 j = (if j = 15 then -1 else 0) + (if j = 20 then 2 else 0) := by
  simp only [TTtPlus, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TTt_row_20, TtT_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem fourTTtPlus_row_20 (j : Fin 24) : fourTTtPlus 20 j = (if j = 15 then -4 else 0) + (if j = 20 then 8 else 0) := by
  simp only [fourTTtPlus, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TTtPlus_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C2_row_20 (j : Fin 24) : C2 20 j = (if j = 15 then -8 else 0) + (if j = 20 then 8 else 0) := by
  simp only [C2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, fourTx_row_20, fourTTtPlus_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Y_row_20 (j : Fin 24) : Y 20 j = (if j = 2 then 1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_2 (j : Fin 24) : L 2 j = (if j = 1 then 1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem YL_row_20 (j : Fin 24) : YL 20 j = (if j = 1 then 1 else 0) := by
  simp only [YL, Matrix.mul_apply, Y_row_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [L_row_2]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1a_row_20 (j : Fin 24) : c1a 20 j = (if j = 1 then (-16 / 3 : ℝ) else 0) := by
  simp only [c1a, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, YL_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem X_row_20 (j : Fin 24) : X 20 j = (if j = 5 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XTx_row_20 (j : Fin 24) : XTx 20 j = (if j = 6 then 1 else 0) := by
  simp only [XTx, Matrix.mul_apply, X_row_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Tx_row_5]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1b_row_20 (j : Fin 24) : c1b 20 j = (if j = 6 then (8 / 3 : ℝ) else 0) := by
  simp only [c1b, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, XTx_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1ab_row_20 (j : Fin 24) : c1ab 20 j = (if j = 1 then (-16 / 3 : ℝ) else 0) + (if j = 6 then (8 / 3 : ℝ) else 0) := by
  simp only [c1ab, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c1a_row_20, c1b_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XTt_row_20 (j : Fin 24) : XTt 20 j = (if j = 1 then 1 else 0) := by
  simp only [XTt, Matrix.mul_apply, X_row_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Tt_row_5]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1c_row_20 (j : Fin 24) : c1c 20 j = (if j = 1 then (-16 / 3 : ℝ) else 0) := by
  simp only [c1c, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, XTt_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1abc_row_20 (j : Fin 24) : c1abc 20 j = (if j = 1 then (-32 / 3 : ℝ) else 0) + (if j = 6 then (8 / 3 : ℝ) else 0) := by
  simp only [c1abc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c1ab_row_20, c1c_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem LTx_row_2 (j : Fin 24) : LTx 2 j = (if j = 6 then -1 else 0) := by
  simp only [LTx, Matrix.mul_apply, L_row_2]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Tx_row_1]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_2 (j : Fin 24) : Tx 2 j = (if j = 21 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TxL_row_2 (j : Fin 24) : TxL 2 j = 0 := by
  simp only [TxL, Matrix.mul_apply, Tx_row_2]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [L_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem negTxL_row_2 (j : Fin 24) : negTxL 2 j = 0 := by
  simp only [negTxL, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TxL_row_2]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem comm_row_2 (j : Fin 24) : comm 2 j = (if j = 6 then -1 else 0) := by
  simp only [comm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, LTx_row_2, negTxL_row_2]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Ycomm_row_20 (j : Fin 24) : Ycomm 20 j = (if j = 6 then -1 else 0) := by
  simp only [Ycomm, Matrix.mul_apply, Y_row_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [comm_row_2]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1d_row_20 (j : Fin 24) : c1d 20 j = (if j = 6 then (-8 / 3 : ℝ) else 0) := by
  simp only [c1d, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Ycomm_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C1_row_20 (j : Fin 24) : C1 20 j = (if j = 1 then (-32 / 3 : ℝ) else 0) := by
  simp only [C1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c1abc_row_20, c1d_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0a_row_20 (j : Fin 24) : c0a 20 j = (if j = 10 then (-16 / 3 : ℝ) else 0) := by
  simp only [c0a, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tt_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Y_row_5 (j : Fin 24) : Y 5 j = (if j = 11 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XY_row_20 (j : Fin 24) : XY 20 j = (if j = 11 then 1 else 0) := by
  simp only [XY, Matrix.mul_apply, X_row_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Y_row_5]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XYL_row_20 (j : Fin 24) : XYL 20 j = (if j = 10 then 1 else 0) := by
  simp only [XYL, Matrix.mul_apply, XY_row_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [L_row_11]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0b_row_20 (j : Fin 24) : c0b 20 j = (if j = 10 then (-16 / 3 : ℝ) else 0) := by
  simp only [c0b, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, XYL_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0ab_row_20 (j : Fin 24) : c0ab 20 j = (if j = 10 then (-32 / 3 : ℝ) else 0) := by
  simp only [c0ab, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c0a_row_20, c0b_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TtTt_row_20 (j : Fin 24) : TtTt 20 j = (if j = 20 then 1 else 0) := by
  simp only [TtTt, Matrix.mul_apply, Tt_row_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Tt_row_10]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0c_row_20 (j : Fin 24) : c0c 20 j = (if j = 20 then 16 else 0) := by
  simp only [c0c, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TtTt_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C0_row_20 (j : Fin 24) : C0 20 j = (if j = 10 then (-32 / 3 : ℝ) else 0) + (if j = 20 then 16 else 0) := by
  simp only [C0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c0ab_row_20, c0c_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem GG_row_21 (j : Fin 24) : GG 21 j = (if j = 21 then -1 else 0) := by
  simp only [GG, Matrix.mul_apply, G_row_21]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem GL_row_21 (j : Fin 24) : GL 21 j = 0 := by
  simp only [GL, Matrix.mul_apply, G_row_21]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [L_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem LL_row_21 (j : Fin 24) : LL 21 j = 0 := by
  simp only [LL, Matrix.mul_apply, L_row_21]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_21 (j : Fin 24) : Tx 21 j = (if j = 2 then -1 else 0) + (if j = 4 then 1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tt_row_21 (j : Fin 24) : Tt 21 j = 0 := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem T_row_21 (j : Fin 24) : T 21 j = (if j = 2 then -1 else 0) + (if j = 4 then 1 else 0) := by
  simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_21, Tt_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tt_row_2 (j : Fin 24) : Tt 2 j = (if j = 4 then 1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem T_row_2 (j : Fin 24) : T 2 j = (if j = 4 then 1 else 0) + (if j = 21 then -1 else 0) := by
  simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_2, Tt_row_2]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tx_row_4 (j : Fin 24) : Tx 4 j = (if j = 21 then 1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tt_row_4 (j : Fin 24) : Tt 4 j = (if j = 2 then 1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem T_row_4 (j : Fin 24) : T 4 j = (if j = 2 then 1 else 0) + (if j = 21 then 1 else 0) := by
  simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_4, Tt_row_4]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TT_row_21 (j : Fin 24) : TT 21 j = (if j = 2 then 1 else 0) + (if j = 4 then -1 else 0) + (if j = 21 then 2 else 0) := by
  simp only [TT, Matrix.mul_apply, T_row_21]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [T_row_2, T_row_4]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C4_row_21 (j : Fin 24) : C4 21 j = (if j = 21 then 2 else 0) := by
  simp only [C4, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, T_row_21, TT_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem fourTx_row_21 (j : Fin 24) : fourTx 21 j = (if j = 2 then -4 else 0) + (if j = 4 then 4 else 0) := by
  simp only [fourTx, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tx_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TTt_row_21 (j : Fin 24) : TTt 21 j = (if j = 2 then 1 else 0) + (if j = 4 then -1 else 0) := by
  simp only [TTt, Matrix.mul_apply, T_row_21]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Tt_row_2, Tt_row_4]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TtT_row_21 (j : Fin 24) : TtT 21 j = 0 := by
  simp only [TtT, Matrix.mul_apply, Tt_row_21]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TTtPlus_row_21 (j : Fin 24) : TTtPlus 21 j = (if j = 2 then 1 else 0) + (if j = 4 then -1 else 0) := by
  simp only [TTtPlus, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TTt_row_21, TtT_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem fourTTtPlus_row_21 (j : Fin 24) : fourTTtPlus 21 j = (if j = 2 then 4 else 0) + (if j = 4 then -4 else 0) := by
  simp only [fourTTtPlus, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TTtPlus_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C2_row_21 (j : Fin 24) : C2 21 j = 0 := by
  simp only [C2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, fourTx_row_21, fourTTtPlus_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Y_row_21 (j : Fin 24) : Y 21 j = (if j = 15 then 1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_15 (j : Fin 24) : L 15 j = 0 := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem YL_row_21 (j : Fin 24) : YL 21 j = 0 := by
  simp only [YL, Matrix.mul_apply, Y_row_21]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [L_row_15]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1a_row_21 (j : Fin 24) : c1a 21 j = 0 := by
  simp only [c1a, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, YL_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem X_row_21 (j : Fin 24) : X 21 j = (if j = 12 then 1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XTx_row_21 (j : Fin 24) : XTx 21 j = (if j = 11 then -1 else 0) + (if j = 19 then -1 else 0) := by
  simp only [XTx, Matrix.mul_apply, X_row_21]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Tx_row_12]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1b_row_21 (j : Fin 24) : c1b 21 j = (if j = 11 then (-8 / 3 : ℝ) else 0) + (if j = 19 then (-8 / 3 : ℝ) else 0) := by
  simp only [c1b, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, XTx_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1ab_row_21 (j : Fin 24) : c1ab 21 j = (if j = 11 then (-8 / 3 : ℝ) else 0) + (if j = 19 then (-8 / 3 : ℝ) else 0) := by
  simp only [c1ab, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c1a_row_21, c1b_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Tt_row_12 (j : Fin 24) : Tt 12 j = 0 := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XTt_row_21 (j : Fin 24) : XTt 21 j = 0 := by
  simp only [XTt, Matrix.mul_apply, X_row_21]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Tt_row_12]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1c_row_21 (j : Fin 24) : c1c 21 j = 0 := by
  simp only [c1c, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, XTt_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1abc_row_21 (j : Fin 24) : c1abc 21 j = (if j = 11 then (-8 / 3 : ℝ) else 0) + (if j = 19 then (-8 / 3 : ℝ) else 0) := by
  simp only [c1abc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c1ab_row_21, c1c_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem LTx_row_15 (j : Fin 24) : LTx 15 j = 0 := by
  simp only [LTx, Matrix.mul_apply, L_row_15]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_10 (j : Fin 24) : L 10 j = (if j = 11 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TxL_row_15 (j : Fin 24) : TxL 15 j = (if j = 11 then -1 else 0) + (if j = 19 then -1 else 0) := by
  simp only [TxL, Matrix.mul_apply, Tx_row_15]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [L_row_10, L_row_20]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem negTxL_row_15 (j : Fin 24) : negTxL 15 j = (if j = 11 then 1 else 0) + (if j = 19 then 1 else 0) := by
  simp only [negTxL, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TxL_row_15]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem comm_row_15 (j : Fin 24) : comm 15 j = (if j = 11 then 1 else 0) + (if j = 19 then 1 else 0) := by
  simp only [comm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, LTx_row_15, negTxL_row_15]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Ycomm_row_21 (j : Fin 24) : Ycomm 21 j = (if j = 11 then 1 else 0) + (if j = 19 then 1 else 0) := by
  simp only [Ycomm, Matrix.mul_apply, Y_row_21]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [comm_row_15]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c1d_row_21 (j : Fin 24) : c1d 21 j = (if j = 11 then (8 / 3 : ℝ) else 0) + (if j = 19 then (8 / 3 : ℝ) else 0) := by
  simp only [c1d, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Ycomm_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C1_row_21 (j : Fin 24) : C1 21 j = 0 := by
  simp only [C1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c1abc_row_21, c1d_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0a_row_21 (j : Fin 24) : c0a 21 j = 0 := by
  simp only [c0a, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Tt_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem Y_row_12 (j : Fin 24) : Y 12 j = (if j = 6 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XY_row_21 (j : Fin 24) : XY 21 j = (if j = 6 then -1 else 0) := by
  simp only [XY, Matrix.mul_apply, X_row_21]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Y_row_12]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem XYL_row_21 (j : Fin 24) : XYL 21 j = 0 := by
  simp only [XYL, Matrix.mul_apply, XY_row_21]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [L_row_6]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0b_row_21 (j : Fin 24) : c0b 21 j = 0 := by
  simp only [c0b, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, XYL_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0ab_row_21 (j : Fin 24) : c0ab 21 j = 0 := by
  simp only [c0ab, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c0a_row_21, c0b_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem TtTt_row_21 (j : Fin 24) : TtTt 21 j = 0 := by
  simp only [TtTt, Matrix.mul_apply, Tt_row_21]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem c0c_row_21 (j : Fin 24) : c0c 21 j = 0 := by
  simp only [c0c, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, TtTt_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem C0_row_21 (j : Fin 24) : C0 21 j = 0 := by
  simp only [C0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c0ab_row_21, c0c_row_21]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]


theorem N_normal (h r : ℝ) : ZPN209.litN h r = r ^ 4 • C4 + (r ^ 2 * h ^ 2) • C2 + (r * h ^ 3) • C1 + h ^ 4 • C0 := by
  rw [CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form]
  dsimp only [C4, TT, C2, fourTx, fourTTtPlus, TTtPlus, TTt, TtT, C1, c1ab, c1abc, c1a, c1b, c1c, c1d, YL, XTx, XTt, Ycomm, comm, negTxL, LTx, TxL, C0, c0ab, c0a, c0b, c0c, XYL, XY, TtTt, Tx, Tt, T]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_sub]
  module

theorem N_row_6 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 6 j = if j = 6 then 2 * r ^ 4 else 0 := by
  rw [N_normal]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, C4_row_6, C2_row_6, C1_row_6, C0_row_6]
  by_cases e : j = 6 <;> simp [e] <;> ring

theorem N_row_21 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 21 j = if j = 21 then 2 * r ^ 4 else 0 := by
  rw [N_normal]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, C4_row_21, C2_row_21, C1_row_21, C0_row_21]
  by_cases e : j = 21 <;> simp [e] <;> ring

theorem N_row_20 (h r : ℝ) (j : Fin 24) :
    ZPN209.litN h r 20 j =
      (if j = 1 then -(32 / 3 : ℝ) * r * h ^ 3 else 0) +
      (if j = 10 then -2 * r ^ 4 - (32 / 3 : ℝ) * h ^ 4 else 0) +
      (if j = 15 then -2 * r ^ 4 - 8 * r ^ 2 * h ^ 2 else 0) +
      (if j = 20 then 2 * r ^ 4 + 8 * r ^ 2 * h ^ 2 + 16 * h ^ 4 else 0) := by
  rw [N_normal]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, C4_row_20, C2_row_20, C1_row_20, C0_row_20]
  by_cases e1 : j = 1
  · subst e1; norm_num [Fin.ext_iff, val24_1, val24_10, val24_15, val24_20]; ring
  by_cases e10 : j = 10
  · subst e10; norm_num [Fin.ext_iff, val24_1, val24_10, val24_15, val24_20]; ring
  by_cases e15 : j = 15
  · subst e15; norm_num [Fin.ext_iff, val24_1, val24_10, val24_15, val24_20]; ring
  by_cases e20 : j = 20
  · subst e20; norm_num [Fin.ext_iff, val24_1, val24_10, val24_15, val24_20]; ring
  simp [e1, e10, e15, e20]

/-- Strict half-angle chart (ported verbatim from accepted
work/parallel-kw/mw43-s16r02239-627-7a8485/src/CPhysTail016Row02Clearing237.lean:380). -/
theorem chart_half (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    p (2 * z / (1 + z ^ 2)) = ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 ∧
    s (2 * z / (1 + z ^ 2)) = (1 - z ^ 2) / (1 + z ^ 2) ∧
    q (2 * z / (1 + z ^ 2)) = (3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2) := by
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hp : p (2 * z / (1 + z ^ 2)) = ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 := by
    unfold p; field_simp; ring
  refine ⟨hp, ?_, ?_⟩
  · unfold s; rw [hp]
    apply Real.sqrt_sq
    have hb : 0 ≤ 1 - z ^ 2 := by nlinarith
    positivity
  · unfold q; field_simp; ring

/-- The chart point lies in the strict F57L range 0 < h < 1. -/
theorem chart_range (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    0 < 2 * z / (1 + z ^ 2) ∧ 2 * z / (1 + z ^ 2) < 1 := by
  have hd : (0 : ℝ) < 1 + z ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hd]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hz1)]

/-- NWF homogeneity at the chart: litN h (s h) = d^-4 litN (2z) b. -/
theorem litN_homog (z : ℝ) :
    ZPN209.litN (2 * z / (1 + z ^ 2)) ((1 - z ^ 2) / (1 + z ^ 2)) =
      ((1 + z ^ 2) ^ 4)⁻¹ • ZPN209.litN (2 * z) (1 - z ^ 2) := by
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  rw [CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form,
    CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- W scaling: mu (h^2 q(h)^2)^-1 d^-4 = 9 d^20 at the strict chart. -/
theorem w_scale (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    (4 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 18) *
      (((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ *
        ((1 + z ^ 2) ^ 4)⁻¹) = 9 * (1 + z ^ 2) ^ 20 := by
  obtain ⟨-, -, hq⟩ := chart_half z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  rw [hq]
  field_simp
  ring

/-- Realification of a lifted real matrix commutes with real scaling, entrywise. -/
theorem rho_lift_smul (c : ℝ) (A : Mat24) (i j : Fin (24 + 24)) :
    Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (lift (c • A) r q).re)
          (fun q : Fin 24 => -(lift (c • A) r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (lift (c • A) r q).im)
          (fun q : Fin 24 => (lift (c • A) r q).re) j) i =
      c * Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (lift A r q).re)
          (fun q : Fin 24 => -(lift A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (lift A r q).im)
          (fun q : Fin 24 => (lift A r q).re) j) i := by
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Fin.addCases_left, Fin.addCases_right] <;>
    simp [lift, Matrix.map_apply, Matrix.smul_apply]

/-- W identification, entrywise: mu * ((h^2 q^2)^-1 * rho(lift(litN h (s h))) i j)
= 9 d^20 * rho(lift(litN (2z) b)) i j at the strict chart. -/
theorem w_identification (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin (24 + 24)) :
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let rho : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i;
    (4 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 18) *
      (((h ^ 2 * (q h) ^ 2)⁻¹ • rho (lift (ZPN209.litN h (s h)))) i j) =
      9 * (1 + z ^ 2) ^ 20 * rho (lift (ZPN209.litN (2 * z) (1 - z ^ 2))) i j := by
  intro h rho
  obtain ⟨-, hs, -⟩ := chart_half z hz0 hz1
  have e1 : rho (lift (ZPN209.litN h (s h))) i j =
      ((1 + z ^ 2) ^ 4)⁻¹ * rho (lift (ZPN209.litN (2 * z) (1 - z ^ 2))) i j := by
    simp only [h, hs, litN_homog]
    exact rho_lift_smul _ _ i j
  rw [Matrix.smul_apply, smul_eq_mul, e1, ← w_scale z hz0 hz1]
  ring

/-- Cleared F57L expansion at the strict chart, for arbitrary Cj (the statement's telescope
from `let α` through `let H`, copied byte-for-byte from STATEMENT.lean lines 546-583). -/
theorem cleared_expansion (Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin (24 + 24)) :
    let α : ℝ := 556 / 557;
    let δ : ℝ := 1 / 557;
    let Λ : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM;
    let Corr : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      ∑ j : Fin 8, ((2 * t - 1) ^ j.val) • Cj j;
    let Corrp : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      ∑ j : Fin 8, (2 * (j.val : ℝ) * (2 * t - 1) ^ (j.val - 1)) • Cj j;
    let S : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (t • Λ - (p t / (2 * t)) • 1) + (t * p t) • Corr t;
    let Sp : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (Λ + (1 / (2 * t ^ 2) + 1 / 2) • 1) +
      (1 - 3 * t ^ 2) • Corr t + (t * p t) • Corrp t;
    let B : ℝ → Mat24 := fun t => (M t).transpose * C t;
    let R : ℝ → Mat24 := fun t => B t * (G + a t • L) +
      (M t).transpose * V0 t - (1 / 2 : ℝ) • (1 : Mat24);
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j =>
      (R t i j : ℂ) + Complex.I * (B t i j : ℂ);
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ);
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
    let F : Matrix (Fin 24) (Fin 24) ℂ := Gc + Complex.I • 1;
    let Qinput : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (((1 / 4 + 1 / t ^ 2 : ℝ) : ℂ)) • 1 +
      (((p t)⁻¹ : ℝ) : ℂ) • (F.conjTranspose * F);
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t => (s t : ℂ) • (Xc * Z t);
    let Kp : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j => deriv (fun v => K v i j) t;
    let Pm : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (Z t).conjTranspose * Z t - Kp t - (δ : ℂ) • Qinput t;
    let rho : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i;
    let H : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      rho (Pm t) - (α * p t)⁻¹ • (S t * S t) + Sp t;
    let h : ℝ := 2 * z / (1 + z ^ 2);
    (4 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 18) * H h i j =
      9 * (1 + z ^ 2) ^ 20 * rho (lift (ZPN209.litN (2 * z) (1 - z ^ 2))) i j +
      (4 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 18) *
        ((α • (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM +
          (2 : ℝ) • Λ + 1) +
        ((α / 4 - δ) / h ^ 2) • 1 +
        rho ((4 * Complex.I / (q h : ℂ)) •
          ((1 - Complex.I • Gc) * lift L) -
          (((4 * p h / (q h) ^ 2 : ℝ) : ℂ)) • (lift L * lift L)) +
        (2 - 4 * h ^ 2) • Corr h + (h * p h) • Corrp h -
        (h ^ 2) • (Λ * Corr h + Corr h * Λ) -
        (h ^ 2 * p h / α) • (Corr h * Corr h) :
          Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) i j) := by
  intro α δ Λ Corr Corrp S Sp B R Z Xc Gc F Qinput K Kp Pm rho H h
  obtain ⟨h0, h1⟩ := chart_range z hz0 hz1
  have hF : H h =
      (h ^ 2 * (q h) ^ 2)⁻¹ • rho (lift (ZPN209.litN h (s h))) +
      α • (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM +
        (2 : ℝ) • Λ + 1) +
      ((α / 4 - δ) / h ^ 2) • 1 +
      rho ((4 * Complex.I / (q h : ℂ)) •
        ((1 - Complex.I • Gc) * lift L) -
        (((4 * p h / (q h) ^ 2 : ℝ) : ℂ)) • (lift L * lift L)) +
      (2 - 4 * h ^ 2) • Corr h + (h * p h) • Corrp h -
      (h ^ 2) • (Λ * Corr h + Corr h * Λ) -
      (h ^ 2 * p h / α) • (Corr h * Corr h) :=
    CPhysUnit557RawResidualExpansion240.literal_raw_unit557_residual_expansion Cj h h0 h1
  have hW : (4 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 18) *
      (((h ^ 2 * (q h) ^ 2)⁻¹ • rho (lift (ZPN209.litN h (s h)))) i j) =
      9 * (1 + z ^ 2) ^ 20 * rho (lift (ZPN209.litN (2 * z) (1 - z ^ 2))) i j :=
    w_identification z hz0 hz1 i j
  rw [hF]
  simp only [Matrix.add_apply, Matrix.sub_apply]
  linear_combination hW


end CPhysUnit557Rows20_21Clearing272
