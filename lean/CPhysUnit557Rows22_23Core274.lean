import CPhysUnit557RawResidualExpansion240

import CPhysMeridianQuarticNormalForm237

import Mathlib.Tactic.FinCases

set_option autoImplicit false

open KWCPhys363 KWCPhysFrame007

open scoped Matrix BigOperators

namespace CPhysUnit557Rows22_23Clearing272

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

theorem G_row_7 (j : Fin 24) : G 7 j = (if j = 8 then -1 else 0) + (if j = 22 then 1 else 0) := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_7 (j : Fin 24) : L 7 j = (if j = 8 then -1 else 0) := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_8 (j : Fin 24) : G 8 j = (if j = 7 then 1 else 0) + (if j = 23 then 1 else 0) := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_8 (j : Fin 24) : L 8 j = (if j = 7 then 1 else 0) := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_22 (j : Fin 24) : L 22 j = (if j = 23 then -1 else 0) := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem L_row_23 (j : Fin 24) : L 23 j = (if j = 22 then 1 else 0) := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_22 (j : Fin 24) : G 22 j = (if j = 7 then -1 else 0) + (if j = 23 then -1 else 0) := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem G_row_23 (j : Fin 24) : G 23 j = (if j = 8 then -1 else 0) + (if j = 22 then 1 else 0) := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem GL_row_22 (j : Fin 24) : (G * L) 22 j = (if j = 8 then 1 else 0) + (if j = 22 then -1 else 0) := by
  simp only [Matrix.mul_apply, G_row_22]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [L_row_7, L_row_23]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem LL_row_22 (j : Fin 24) : (L * L) 22 j = (if j = 22 then -1 else 0) := by
  simp only [Matrix.mul_apply, L_row_22]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [L_row_23]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem GL_row_23 (j : Fin 24) : (G * L) 23 j = (if j = 7 then -1 else 0) + (if j = 23 then -1 else 0) := by
  simp only [Matrix.mul_apply, G_row_23]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [L_row_8, L_row_22]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem LL_row_23 (j : Fin 24) : (L * L) 23 j = (if j = 23 then -1 else 0) := by
  simp only [Matrix.mul_apply, L_row_23]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [L_row_22]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem mul_row {A B : Mat24} {i : Fin 24} {f : Fin 24 → ℝ}
    (hA : ∀ k, A i k = f k) (j : Fin 24) : (A * B) i j = ∑ k, f k * B k j := by
  rw [Matrix.mul_apply]
  simp only [hA]

theorem tx_r22 : ∀ j : Fin 24, Tx 22 j = (if j = 3 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r22 : ∀ j : Fin 24, Tt 22 j = (if j = 8 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r22 : ∀ j : Fin 24, (Tx + Tt) 22 j = (if j = 3 then (-1 : ℝ) else 0) + (if j = 8 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r22, tt_r22]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem tx_r3 : ∀ j : Fin 24, Tx 3 j = (if j = 8 then (1 : ℝ) else 0) + (if j = 22 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r3 : ∀ j : Fin 24, Tt 3 j = 0 := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r3 : ∀ j : Fin 24, (Tx + Tt) 3 j = (if j = 8 then (1 : ℝ) else 0) + (if j = 22 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r3, tt_r3]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem tx_r8 : ∀ j : Fin 24, Tx 8 j = (if j = 3 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r8 : ∀ j : Fin 24, Tt 8 j = (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r8 : ∀ j : Fin 24, (Tx + Tt) 8 j = (if j = 3 then (1 : ℝ) else 0) + (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r8, tt_r8]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_t_t_r22 : ∀ j : Fin 24, ((Tx + Tt) * (Tx + Tt)) 22 j = (if j = 3 then (1 : ℝ) else 0) + (if j = 8 then (-1 : ℝ) else 0) + (if j = 22 then (2 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r3, t_r8]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_t_tt_r22 : ∀ j : Fin 24, ((Tx + Tt) * Tt) 22 j = (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r3, tt_r8]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_tt_t_r22 : ∀ j : Fin 24, (Tt * (Tx + Tt)) 22 j = (if j = 3 then (1 : ℝ) else 0) + (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r8]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem y_r22 : ∀ j : Fin 24, Y 22 j = (if j = 16 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r16 : ∀ j : Fin 24, L 16 j = (if j = 17 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_l_r22 : ∀ j : Fin 24, (Y * L) 22 j = (if j = 17 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r16]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem x_r22 : ∀ j : Fin 24, X 22 j = (if j = 13 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r13 : ∀ j : Fin 24, Tx 13 j = (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tx_r22 : ∀ j : Fin 24, (X * Tx) 22 j = (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r13]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem tt_r13 : ∀ j : Fin 24, Tt 13 j = (if j = 17 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tt_r22 : ∀ j : Fin 24, (X * Tt) 22 j = (if j = 17 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r13]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem tx_r17 : ∀ j : Fin 24, Tx 17 j = (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_l_tx_r16 : ∀ j : Fin 24, (L * Tx) 16 j = (if j = 18 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row l_r16]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r17]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem tx_r16 : ∀ j : Fin 24, Tx 16 j = (if j = 9 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r9 : ∀ j : Fin 24, L 9 j = 0 := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tx_l_r16 : ∀ j : Fin 24, (Tx * L) 16 j = 0 := by
  intro j
  rw [mul_row tx_r16]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r9]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem sub_mul_l_tx_mul_tx_l_r16 : ∀ j : Fin 24, (L * Tx - Tx * L) 16 j = (if j = 18 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.sub_apply, mul_l_tx_r16, mul_tx_l_r16]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_y_sub_mul_l_tx_mul_tx_l_r22 : ∀ j : Fin 24, (Y * (L * Tx - Tx * L)) 22 j = (if j = 18 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, sub_mul_l_tx_mul_tx_l_r16]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem y_r13 : ∀ j : Fin 24, Y 13 j = (if j = 7 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_y_r22 : ∀ j : Fin 24, (X * Y) 22 j = (if j = 7 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, y_r13]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem l_r7 : ∀ j : Fin 24, L 7 j = (if j = 8 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_mul_x_y_l_r22 : ∀ j : Fin 24, (X * Y * L) 22 j = (if j = 8 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row mul_x_y_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r7]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_tt_tt_r22 : ∀ j : Fin 24, (Tt * Tt) 22 j = (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r8]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem tx_r23 : ∀ j : Fin 24, Tx 23 j = (if j = 0 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r23 : ∀ j : Fin 24, Tt 23 j = (if j = 7 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r23 : ∀ j : Fin 24, (Tx + Tt) 23 j = (if j = 0 then (1 : ℝ) else 0) + (if j = 7 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r23, tt_r23]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem tx_r0 : ∀ j : Fin 24, Tx 0 j = (if j = 7 then (1 : ℝ) else 0) + (if j = 23 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r0 : ∀ j : Fin 24, Tt 0 j = 0 := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r0 : ∀ j : Fin 24, (Tx + Tt) 0 j = (if j = 7 then (1 : ℝ) else 0) + (if j = 23 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r0, tt_r0]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem tx_r7 : ∀ j : Fin 24, Tx 7 j = (if j = 0 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r7 : ∀ j : Fin 24, Tt 7 j = (if j = 23 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r7 : ∀ j : Fin 24, (Tx + Tt) 7 j = (if j = 0 then (1 : ℝ) else 0) + (if j = 23 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r7, tt_r7]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_t_t_r23 : ∀ j : Fin 24, ((Tx + Tt) * (Tx + Tt)) 23 j = (if j = 0 then (-1 : ℝ) else 0) + (if j = 7 then (1 : ℝ) else 0) + (if j = 23 then (2 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r0, t_r7]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_t_tt_r23 : ∀ j : Fin 24, ((Tx + Tt) * Tt) 23 j = (if j = 23 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r0, tt_r7]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_tt_t_r23 : ∀ j : Fin 24, (Tt * (Tx + Tt)) 23 j = (if j = 0 then (-1 : ℝ) else 0) + (if j = 23 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r7]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem y_r23 : ∀ j : Fin 24, Y 23 j = (if j = 17 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r17 : ∀ j : Fin 24, L 17 j = (if j = 16 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_l_r23 : ∀ j : Fin 24, (Y * L) 23 j = (if j = 16 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r17]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem x_r23 : ∀ j : Fin 24, X 23 j = (if j = 14 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r14 : ∀ j : Fin 24, Tx 14 j = (if j = 9 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tx_r23 : ∀ j : Fin 24, (X * Tx) 23 j = (if j = 9 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r14]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem tt_r14 : ∀ j : Fin 24, Tt 14 j = (if j = 16 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tt_r23 : ∀ j : Fin 24, (X * Tt) 23 j = (if j = 16 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r14]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_l_tx_r17 : ∀ j : Fin 24, (L * Tx) 17 j = (if j = 9 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row l_r17]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r16]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem l_r18 : ∀ j : Fin 24, L 18 j = 0 := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tx_l_r17 : ∀ j : Fin 24, (Tx * L) 17 j = 0 := by
  intro j
  rw [mul_row tx_r17]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r18]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem sub_mul_l_tx_mul_tx_l_r17 : ∀ j : Fin 24, (L * Tx - Tx * L) 17 j = (if j = 9 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.sub_apply, mul_l_tx_r17, mul_tx_l_r17]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_y_sub_mul_l_tx_mul_tx_l_r23 : ∀ j : Fin 24, (Y * (L * Tx - Tx * L)) 23 j = (if j = 9 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, sub_mul_l_tx_mul_tx_l_r17]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem y_r14 : ∀ j : Fin 24, Y 14 j = (if j = 8 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_y_r23 : ∀ j : Fin 24, (X * Y) 23 j = (if j = 8 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, y_r14]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem l_r8 : ∀ j : Fin 24, L 8 j = (if j = 7 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_mul_x_y_l_r23 : ∀ j : Fin 24, (X * Y * L) 23 j = (if j = 7 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row mul_x_y_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r8]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_tt_tt_r23 : ∀ j : Fin 24, (Tt * Tt) 23 j = (if j = 23 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r7]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem l_r22 : ∀ j : Fin 24, L 22 j = (if j = 23 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r23 : ∀ j : Fin 24, L 23 j = (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]


theorem nwf (h r : ℝ) : ZPN209.litN h r =
    r ^ 4 • ((Tx + Tt) + (Tx + Tt) * (Tx + Tt)) +
    (r ^ 2 * h ^ 2) • ((4 : ℝ) • Tx + (4 : ℝ) • ((Tx + Tt) * Tt + Tt * (Tx + Tt))) +
    (r * h ^ 3) • ((-(16 / 3 : ℝ)) • (Y * L) + (8 / 3 : ℝ) • (X * Tx) -
      (16 / 3 : ℝ) • (X * Tt) + (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))) +
    h ^ 4 • ((16 / 3 : ℝ) • Tt - (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)) :=
  CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r

theorem n_r22 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 22 j =
    (if j = 22 then 16*h ^ 4 + 8*h ^ 2*r ^ 2 + 2*r ^ 4 else 0) := by
  rw [nwf]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    tx_r22, tt_r22, t_r22, tx_r3, tt_r3, t_r3, tx_r8, tt_r8, t_r8, mul_t_t_r22, mul_t_tt_r22, mul_tt_t_r22, y_r22, l_r16, mul_y_l_r22, x_r22, tx_r13, mul_x_tx_r22, tt_r13, mul_x_tt_r22, tx_r17, mul_l_tx_r16, tx_r16, l_r9, mul_tx_l_r16, sub_mul_l_tx_mul_tx_l_r16, mul_y_sub_mul_l_tx_mul_tx_l_r22, y_r13, mul_x_y_r22, l_r7, mul_mul_x_y_l_r22, mul_tt_tt_r22]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem n_r23 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 23 j =
    (if j = 23 then 16*h ^ 4 + 8*h ^ 2*r ^ 2 + 2*r ^ 4 else 0) := by
  rw [nwf]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    tx_r22, tt_r22, t_r22, tx_r3, tt_r3, t_r3, tx_r8, tt_r8, t_r8, mul_t_t_r22, mul_t_tt_r22, mul_tt_t_r22, y_r22, l_r16, mul_y_l_r22, x_r22, tx_r13, mul_x_tx_r22, tt_r13, mul_x_tt_r22, tx_r17, mul_l_tx_r16, tx_r16, l_r9, mul_tx_l_r16, sub_mul_l_tx_mul_tx_l_r16, mul_y_sub_mul_l_tx_mul_tx_l_r22, y_r13, mul_x_y_r22, l_r7, mul_mul_x_y_l_r22, mul_tt_tt_r22, tx_r23, tt_r23, t_r23, tx_r0, tt_r0, t_r0, tx_r7, tt_r7, t_r7, mul_t_t_r23, mul_t_tt_r23, mul_tt_t_r23, y_r23, l_r17, mul_y_l_r23, x_r23, tx_r14, mul_x_tx_r23, tt_r14, mul_x_tt_r23, mul_l_tx_r17, l_r18, mul_tx_l_r17, sub_mul_l_tx_mul_tx_l_r17, mul_y_sub_mul_l_tx_mul_tx_l_r23, y_r14, mul_x_y_r23, l_r8, mul_mul_x_y_l_r23, mul_tt_tt_r23]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring


theorem N_row_22 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 22 j = if j = 22 then 2 * r ^ 4 + 8 * r ^ 2 * h ^ 2 + 16 * h ^ 4 else 0 := by
  rw [n_r22]
  by_cases e : j = 22 <;> simp [e] <;> ring

theorem N_row_23 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 23 j = if j = 23 then 2 * r ^ 4 + 8 * r ^ 2 * h ^ 2 + 16 * h ^ 4 else 0 := by
  rw [n_r23]
  by_cases e : j = 23 <;> simp [e] <;> ring

end CPhysUnit557Rows22_23Clearing272
