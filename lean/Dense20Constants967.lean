import Dense20Data967
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace Dense20Constants967
open CPhysUnit557Rows20_21Clearing272

theorem g1_1 (j : Fin 24) : G 1 j = (if j = 2 then -1 else 0) := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g1_2 (j : Fin 24) : G 2 j = (if j = 1 then 1 else 0) := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g1_4 (j : Fin 24) : G 4 j = (if j = 5 then -1 else 0) := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g1_5 (j : Fin 24) : G 5 j = (if j = 4 then 1 else 0) := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g1_10 (j : Fin 24) : G 10 j = (if j = 11 then -1 else 0) + (if j = 19 then -1 else 0) := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g1_11 (j : Fin 24) : G 11 j = (if j = 10 then 1 else 0) + (if j = 20 then -1 else 0) := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g1_12 (j : Fin 24) : G 12 j = 0 := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g1_15 (j : Fin 24) : G 15 j = 0 := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g1_19 (j : Fin 24) : G 19 j = (if j = 10 then 1 else 0) + (if j = 20 then -1 else 0) := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g1_20 (j : Fin 24) : G 20 j = (if j = 11 then 1 else 0) + (if j = 19 then 1 else 0) := by
  simp only [G, CPhysUnitLambda145.j_table]
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g2_1 (j : Fin 24) : (G*G) 1 j = (if j = 1 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g1_1]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g2_2 (j : Fin 24) : (G*G) 2 j = (if j = 2 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g1_2]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g2_4 (j : Fin 24) : (G*G) 4 j = (if j = 4 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g1_4]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g2_5 (j : Fin 24) : (G*G) 5 j = (if j = 5 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g1_5]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g2_10 (j : Fin 24) : (G*G) 10 j = (if j = 10 then -2 else 0) + (if j = 20 then 2 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g1_10]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g2_11 (j : Fin 24) : (G*G) 11 j = (if j = 11 then -2 else 0) + (if j = 19 then -2 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g1_11]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g2_12 (j : Fin 24) : (G*G) 12 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [g1_12]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g2_15 (j : Fin 24) : (G*G) 15 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [g1_15]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g2_19 (j : Fin 24) : (G*G) 19 j = (if j = 11 then -2 else 0) + (if j = 19 then -2 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g1_19]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g2_20 (j : Fin 24) : (G*G) 20 j = (if j = 10 then 2 else 0) + (if j = 20 then -2 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g1_20]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g3_1 (j : Fin 24) : ((G*G)*G) 1 j = (if j = 2 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_1]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g3_2 (j : Fin 24) : ((G*G)*G) 2 j = (if j = 1 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_2]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g3_4 (j : Fin 24) : ((G*G)*G) 4 j = (if j = 5 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_4]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g3_5 (j : Fin 24) : ((G*G)*G) 5 j = (if j = 4 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_5]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g3_10 (j : Fin 24) : ((G*G)*G) 10 j = (if j = 11 then 4 else 0) + (if j = 19 then 4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_10]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g3_11 (j : Fin 24) : ((G*G)*G) 11 j = (if j = 10 then -4 else 0) + (if j = 20 then 4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_11]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g3_12 (j : Fin 24) : ((G*G)*G) 12 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [g2_12]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g3_15 (j : Fin 24) : ((G*G)*G) 15 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [g2_15]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g3_19 (j : Fin 24) : ((G*G)*G) 19 j = (if j = 10 then -4 else 0) + (if j = 20 then 4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_19]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g3_20 (j : Fin 24) : ((G*G)*G) 20 j = (if j = 11 then -4 else 0) + (if j = 19 then -4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_20]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g1_1, g1_2, g1_4, g1_5, g1_10, g1_11, g1_12, g1_15, g1_19, g1_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g4_1 (j : Fin 24) : ((G*G)*(G*G)) 1 j = (if j = 1 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_1]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g2_1, g2_2, g2_4, g2_5, g2_10, g2_11, g2_12, g2_15, g2_19, g2_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g4_2 (j : Fin 24) : ((G*G)*(G*G)) 2 j = (if j = 2 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_2]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g2_1, g2_2, g2_4, g2_5, g2_10, g2_11, g2_12, g2_15, g2_19, g2_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g4_4 (j : Fin 24) : ((G*G)*(G*G)) 4 j = (if j = 4 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_4]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g2_1, g2_2, g2_4, g2_5, g2_10, g2_11, g2_12, g2_15, g2_19, g2_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g4_5 (j : Fin 24) : ((G*G)*(G*G)) 5 j = (if j = 5 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_5]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g2_1, g2_2, g2_4, g2_5, g2_10, g2_11, g2_12, g2_15, g2_19, g2_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g4_10 (j : Fin 24) : ((G*G)*(G*G)) 10 j = (if j = 10 then 8 else 0) + (if j = 20 then -8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_10]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g2_1, g2_2, g2_4, g2_5, g2_10, g2_11, g2_12, g2_15, g2_19, g2_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g4_11 (j : Fin 24) : ((G*G)*(G*G)) 11 j = (if j = 11 then 8 else 0) + (if j = 19 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_11]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g2_1, g2_2, g2_4, g2_5, g2_10, g2_11, g2_12, g2_15, g2_19, g2_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g4_12 (j : Fin 24) : ((G*G)*(G*G)) 12 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [g2_12]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g2_1, g2_2, g2_4, g2_5, g2_10, g2_11, g2_12, g2_15, g2_19, g2_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g4_15 (j : Fin 24) : ((G*G)*(G*G)) 15 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [g2_15]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g2_1, g2_2, g2_4, g2_5, g2_10, g2_11, g2_12, g2_15, g2_19, g2_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g4_19 (j : Fin 24) : ((G*G)*(G*G)) 19 j = (if j = 11 then 8 else 0) + (if j = 19 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_19]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g2_1, g2_2, g2_4, g2_5, g2_10, g2_11, g2_12, g2_15, g2_19, g2_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem g4_20 (j : Fin 24) : ((G*G)*(G*G)) 20 j = (if j = 10 then -8 else 0) + (if j = 20 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_20]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [g2_1, g2_2, g2_4, g2_5, g2_10, g2_11, g2_12, g2_15, g2_19, g2_20]
  fin_cases j <;> norm_num [Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_0_0 : Dense20967.Λ 1 1 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1:Fin 24)) (Fin.castAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_0_1 : Dense20967.Λ 1 5 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1:Fin 24)) (Fin.castAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_0_2 : Dense20967.Λ 1 10 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1:Fin 24)) (Fin.castAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_0_3 : Dense20967.Λ 1 15 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1:Fin 24)) (Fin.castAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_0_4 : Dense20967.Λ 1 20 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1:Fin 24)) (Fin.castAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_0_5 : Dense20967.Λ 1 26 = -1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1:Fin 24)) (Fin.natAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_0_6 : Dense20967.Λ 1 28 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1:Fin 24)) (Fin.natAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_0_7 : Dense20967.Λ 1 35 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1:Fin 24)) (Fin.natAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_0_8 : Dense20967.Λ 1 36 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1:Fin 24)) (Fin.natAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_0_9 : Dense20967.Λ 1 43 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1:Fin 24)) (Fin.natAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_1_0 : Dense20967.Λ 5 1 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (5:Fin 24)) (Fin.castAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_1_1 : Dense20967.Λ 5 5 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (5:Fin 24)) (Fin.castAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_1_2 : Dense20967.Λ 5 10 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (5:Fin 24)) (Fin.castAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_1_3 : Dense20967.Λ 5 15 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (5:Fin 24)) (Fin.castAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_1_4 : Dense20967.Λ 5 20 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (5:Fin 24)) (Fin.castAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_1_5 : Dense20967.Λ 5 26 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (5:Fin 24)) (Fin.natAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_1_6 : Dense20967.Λ 5 28 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (5:Fin 24)) (Fin.natAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_1_7 : Dense20967.Λ 5 35 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (5:Fin 24)) (Fin.natAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_1_8 : Dense20967.Λ 5 36 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (5:Fin 24)) (Fin.natAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_1_9 : Dense20967.Λ 5 43 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (5:Fin 24)) (Fin.natAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_2_0 : Dense20967.Λ 10 1 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (10:Fin 24)) (Fin.castAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_2_1 : Dense20967.Λ 10 5 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (10:Fin 24)) (Fin.castAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_2_2 : Dense20967.Λ 10 10 = (3 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (10:Fin 24)) (Fin.castAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_2_3 : Dense20967.Λ 10 15 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (10:Fin 24)) (Fin.castAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_2_4 : Dense20967.Λ 10 20 = (-1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (10:Fin 24)) (Fin.castAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_2_5 : Dense20967.Λ 10 26 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (10:Fin 24)) (Fin.natAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_2_6 : Dense20967.Λ 10 28 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (10:Fin 24)) (Fin.natAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_2_7 : Dense20967.Λ 10 35 = (-1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (10:Fin 24)) (Fin.natAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_2_8 : Dense20967.Λ 10 36 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (10:Fin 24)) (Fin.natAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_2_9 : Dense20967.Λ 10 43 = (-1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (10:Fin 24)) (Fin.natAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_3_0 : Dense20967.Λ 15 1 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (15:Fin 24)) (Fin.castAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_3_1 : Dense20967.Λ 15 5 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (15:Fin 24)) (Fin.castAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_3_2 : Dense20967.Λ 15 10 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (15:Fin 24)) (Fin.castAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_3_3 : Dense20967.Λ 15 15 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (15:Fin 24)) (Fin.castAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_3_4 : Dense20967.Λ 15 20 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (15:Fin 24)) (Fin.castAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_3_5 : Dense20967.Λ 15 26 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (15:Fin 24)) (Fin.natAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_3_6 : Dense20967.Λ 15 28 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (15:Fin 24)) (Fin.natAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_3_7 : Dense20967.Λ 15 35 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (15:Fin 24)) (Fin.natAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_3_8 : Dense20967.Λ 15 36 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (15:Fin 24)) (Fin.natAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_3_9 : Dense20967.Λ 15 43 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (15:Fin 24)) (Fin.natAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_4_0 : Dense20967.Λ 20 1 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_4_1 : Dense20967.Λ 20 5 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_4_2 : Dense20967.Λ 20 10 = (-1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_4_3 : Dense20967.Λ 20 15 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_4_4 : Dense20967.Λ 20 20 = (3 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_4_5 : Dense20967.Λ 20 26 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_4_6 : Dense20967.Λ 20 28 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_4_7 : Dense20967.Λ 20 35 = (1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_4_8 : Dense20967.Λ 20 36 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_4_9 : Dense20967.Λ 20 43 = (1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_5_0 : Dense20967.Λ 26 1 = -1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2:Fin 24)) (Fin.castAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_5_1 : Dense20967.Λ 26 5 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2:Fin 24)) (Fin.castAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_5_2 : Dense20967.Λ 26 10 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2:Fin 24)) (Fin.castAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_5_3 : Dense20967.Λ 26 15 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2:Fin 24)) (Fin.castAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_5_4 : Dense20967.Λ 26 20 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2:Fin 24)) (Fin.castAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_5_5 : Dense20967.Λ 26 26 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2:Fin 24)) (Fin.natAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_5_6 : Dense20967.Λ 26 28 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2:Fin 24)) (Fin.natAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_5_7 : Dense20967.Λ 26 35 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2:Fin 24)) (Fin.natAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_5_8 : Dense20967.Λ 26 36 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2:Fin 24)) (Fin.natAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_5_9 : Dense20967.Λ 26 43 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2:Fin 24)) (Fin.natAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_6_0 : Dense20967.Λ 28 1 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (4:Fin 24)) (Fin.castAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_6_1 : Dense20967.Λ 28 5 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (4:Fin 24)) (Fin.castAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_6_2 : Dense20967.Λ 28 10 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (4:Fin 24)) (Fin.castAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_6_3 : Dense20967.Λ 28 15 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (4:Fin 24)) (Fin.castAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_6_4 : Dense20967.Λ 28 20 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (4:Fin 24)) (Fin.castAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_6_5 : Dense20967.Λ 28 26 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (4:Fin 24)) (Fin.natAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_6_6 : Dense20967.Λ 28 28 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (4:Fin 24)) (Fin.natAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_6_7 : Dense20967.Λ 28 35 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (4:Fin 24)) (Fin.natAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_6_8 : Dense20967.Λ 28 36 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (4:Fin 24)) (Fin.natAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_6_9 : Dense20967.Λ 28 43 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (4:Fin 24)) (Fin.natAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_7_0 : Dense20967.Λ 35 1 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (11:Fin 24)) (Fin.castAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_7_1 : Dense20967.Λ 35 5 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (11:Fin 24)) (Fin.castAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_7_2 : Dense20967.Λ 35 10 = (-1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (11:Fin 24)) (Fin.castAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_7_3 : Dense20967.Λ 35 15 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (11:Fin 24)) (Fin.castAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_7_4 : Dense20967.Λ 35 20 = (1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (11:Fin 24)) (Fin.castAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_7_5 : Dense20967.Λ 35 26 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (11:Fin 24)) (Fin.natAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_7_6 : Dense20967.Λ 35 28 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (11:Fin 24)) (Fin.natAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_7_7 : Dense20967.Λ 35 35 = (3 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (11:Fin 24)) (Fin.natAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_7_8 : Dense20967.Λ 35 36 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (11:Fin 24)) (Fin.natAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_7_9 : Dense20967.Λ 35 43 = (1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (11:Fin 24)) (Fin.natAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_8_0 : Dense20967.Λ 36 1 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (12:Fin 24)) (Fin.castAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_8_1 : Dense20967.Λ 36 5 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (12:Fin 24)) (Fin.castAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_8_2 : Dense20967.Λ 36 10 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (12:Fin 24)) (Fin.castAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_8_3 : Dense20967.Λ 36 15 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (12:Fin 24)) (Fin.castAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_8_4 : Dense20967.Λ 36 20 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (12:Fin 24)) (Fin.castAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_8_5 : Dense20967.Λ 36 26 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (12:Fin 24)) (Fin.natAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_8_6 : Dense20967.Λ 36 28 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (12:Fin 24)) (Fin.natAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_8_7 : Dense20967.Λ 36 35 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (12:Fin 24)) (Fin.natAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_8_8 : Dense20967.Λ 36 36 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (12:Fin 24)) (Fin.natAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_8_9 : Dense20967.Λ 36 43 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (12:Fin 24)) (Fin.natAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_9_0 : Dense20967.Λ 43 1 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (19:Fin 24)) (Fin.castAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_9_1 : Dense20967.Λ 43 5 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (19:Fin 24)) (Fin.castAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_9_2 : Dense20967.Λ 43 10 = (-1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (19:Fin 24)) (Fin.castAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_9_3 : Dense20967.Λ 43 15 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (19:Fin 24)) (Fin.castAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_9_4 : Dense20967.Λ 43 20 = (1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (19:Fin 24)) (Fin.castAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_9_5 : Dense20967.Λ 43 26 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (19:Fin 24)) (Fin.natAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_9_6 : Dense20967.Λ 43 28 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (19:Fin 24)) (Fin.natAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_9_7 : Dense20967.Λ 43 35 = (1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (19:Fin 24)) (Fin.natAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_9_8 : Dense20967.Λ 43 36 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (19:Fin 24)) (Fin.natAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam1_9_9 : Dense20967.Λ 43 43 = (3 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (19:Fin 24)) (Fin.natAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_0_0 : Dense20967.Λ 2 2 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (2:Fin 24)) (Fin.castAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_0_1 : Dense20967.Λ 2 4 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (2:Fin 24)) (Fin.castAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_0_2 : Dense20967.Λ 2 11 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (2:Fin 24)) (Fin.castAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_0_3 : Dense20967.Λ 2 12 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (2:Fin 24)) (Fin.castAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_0_4 : Dense20967.Λ 2 19 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (2:Fin 24)) (Fin.castAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_0_5 : Dense20967.Λ 2 25 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (2:Fin 24)) (Fin.natAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_0_6 : Dense20967.Λ 2 29 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (2:Fin 24)) (Fin.natAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_0_7 : Dense20967.Λ 2 34 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (2:Fin 24)) (Fin.natAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_0_8 : Dense20967.Λ 2 39 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (2:Fin 24)) (Fin.natAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_0_9 : Dense20967.Λ 2 44 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (2:Fin 24)) (Fin.natAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_2, g2_2, g3_2, g4_2, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_1_0 : Dense20967.Λ 4 2 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (4:Fin 24)) (Fin.castAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_1_1 : Dense20967.Λ 4 4 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (4:Fin 24)) (Fin.castAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_1_2 : Dense20967.Λ 4 11 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (4:Fin 24)) (Fin.castAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_1_3 : Dense20967.Λ 4 12 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (4:Fin 24)) (Fin.castAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_1_4 : Dense20967.Λ 4 19 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (4:Fin 24)) (Fin.castAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_1_5 : Dense20967.Λ 4 25 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (4:Fin 24)) (Fin.natAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_1_6 : Dense20967.Λ 4 29 = -1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (4:Fin 24)) (Fin.natAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_1_7 : Dense20967.Λ 4 34 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (4:Fin 24)) (Fin.natAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_1_8 : Dense20967.Λ 4 39 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (4:Fin 24)) (Fin.natAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_1_9 : Dense20967.Λ 4 44 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (4:Fin 24)) (Fin.natAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_4, g2_4, g3_4, g4_4, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_2_0 : Dense20967.Λ 11 2 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (11:Fin 24)) (Fin.castAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_2_1 : Dense20967.Λ 11 4 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (11:Fin 24)) (Fin.castAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_2_2 : Dense20967.Λ 11 11 = (3 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (11:Fin 24)) (Fin.castAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_2_3 : Dense20967.Λ 11 12 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (11:Fin 24)) (Fin.castAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_2_4 : Dense20967.Λ 11 19 = (1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (11:Fin 24)) (Fin.castAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_2_5 : Dense20967.Λ 11 25 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (11:Fin 24)) (Fin.natAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_2_6 : Dense20967.Λ 11 29 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (11:Fin 24)) (Fin.natAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_2_7 : Dense20967.Λ 11 34 = (1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (11:Fin 24)) (Fin.natAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_2_8 : Dense20967.Λ 11 39 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (11:Fin 24)) (Fin.natAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_2_9 : Dense20967.Λ 11 44 = (-1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (11:Fin 24)) (Fin.natAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_11, g2_11, g3_11, g4_11, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_3_0 : Dense20967.Λ 12 2 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (12:Fin 24)) (Fin.castAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_3_1 : Dense20967.Λ 12 4 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (12:Fin 24)) (Fin.castAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_3_2 : Dense20967.Λ 12 11 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (12:Fin 24)) (Fin.castAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_3_3 : Dense20967.Λ 12 12 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (12:Fin 24)) (Fin.castAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_3_4 : Dense20967.Λ 12 19 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (12:Fin 24)) (Fin.castAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_3_5 : Dense20967.Λ 12 25 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (12:Fin 24)) (Fin.natAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_3_6 : Dense20967.Λ 12 29 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (12:Fin 24)) (Fin.natAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_3_7 : Dense20967.Λ 12 34 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (12:Fin 24)) (Fin.natAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_3_8 : Dense20967.Λ 12 39 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (12:Fin 24)) (Fin.natAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_3_9 : Dense20967.Λ 12 44 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (12:Fin 24)) (Fin.natAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_12, g2_12, g3_12, g4_12, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_4_0 : Dense20967.Λ 19 2 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (19:Fin 24)) (Fin.castAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_4_1 : Dense20967.Λ 19 4 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (19:Fin 24)) (Fin.castAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_4_2 : Dense20967.Λ 19 11 = (1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (19:Fin 24)) (Fin.castAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_4_3 : Dense20967.Λ 19 12 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (19:Fin 24)) (Fin.castAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_4_4 : Dense20967.Λ 19 19 = (3 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (19:Fin 24)) (Fin.castAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_4_5 : Dense20967.Λ 19 25 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (19:Fin 24)) (Fin.natAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_4_6 : Dense20967.Λ 19 29 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (19:Fin 24)) (Fin.natAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_4_7 : Dense20967.Λ 19 34 = (1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (19:Fin 24)) (Fin.natAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_4_8 : Dense20967.Λ 19 39 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (19:Fin 24)) (Fin.natAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_4_9 : Dense20967.Λ 19 44 = (-1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (19:Fin 24)) (Fin.natAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [g1_19, g2_19, g3_19, g4_19, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_5_0 : Dense20967.Λ 25 2 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1:Fin 24)) (Fin.castAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_5_1 : Dense20967.Λ 25 4 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1:Fin 24)) (Fin.castAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_5_2 : Dense20967.Λ 25 11 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1:Fin 24)) (Fin.castAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_5_3 : Dense20967.Λ 25 12 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1:Fin 24)) (Fin.castAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_5_4 : Dense20967.Λ 25 19 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1:Fin 24)) (Fin.castAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_5_5 : Dense20967.Λ 25 25 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1:Fin 24)) (Fin.natAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_5_6 : Dense20967.Λ 25 29 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1:Fin 24)) (Fin.natAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_5_7 : Dense20967.Λ 25 34 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1:Fin 24)) (Fin.natAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_5_8 : Dense20967.Λ 25 39 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1:Fin 24)) (Fin.natAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_5_9 : Dense20967.Λ 25 44 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1:Fin 24)) (Fin.natAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_1, g2_1, g3_1, g4_1, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_6_0 : Dense20967.Λ 29 2 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (5:Fin 24)) (Fin.castAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_6_1 : Dense20967.Λ 29 4 = -1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (5:Fin 24)) (Fin.castAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_6_2 : Dense20967.Λ 29 11 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (5:Fin 24)) (Fin.castAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_6_3 : Dense20967.Λ 29 12 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (5:Fin 24)) (Fin.castAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_6_4 : Dense20967.Λ 29 19 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (5:Fin 24)) (Fin.castAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_6_5 : Dense20967.Λ 29 25 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (5:Fin 24)) (Fin.natAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_6_6 : Dense20967.Λ 29 29 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (5:Fin 24)) (Fin.natAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_6_7 : Dense20967.Λ 29 34 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (5:Fin 24)) (Fin.natAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_6_8 : Dense20967.Λ 29 39 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (5:Fin 24)) (Fin.natAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_6_9 : Dense20967.Λ 29 44 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (5:Fin 24)) (Fin.natAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_5, g2_5, g3_5, g4_5, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_7_0 : Dense20967.Λ 34 2 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (10:Fin 24)) (Fin.castAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_7_1 : Dense20967.Λ 34 4 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (10:Fin 24)) (Fin.castAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_7_2 : Dense20967.Λ 34 11 = (1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (10:Fin 24)) (Fin.castAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_7_3 : Dense20967.Λ 34 12 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (10:Fin 24)) (Fin.castAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_7_4 : Dense20967.Λ 34 19 = (1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (10:Fin 24)) (Fin.castAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_7_5 : Dense20967.Λ 34 25 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (10:Fin 24)) (Fin.natAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_7_6 : Dense20967.Λ 34 29 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (10:Fin 24)) (Fin.natAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_7_7 : Dense20967.Λ 34 34 = (3 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (10:Fin 24)) (Fin.natAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_7_8 : Dense20967.Λ 34 39 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (10:Fin 24)) (Fin.natAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_7_9 : Dense20967.Λ 34 44 = (-1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (10:Fin 24)) (Fin.natAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_10, g2_10, g3_10, g4_10, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_8_0 : Dense20967.Λ 39 2 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (15:Fin 24)) (Fin.castAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_8_1 : Dense20967.Λ 39 4 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (15:Fin 24)) (Fin.castAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_8_2 : Dense20967.Λ 39 11 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (15:Fin 24)) (Fin.castAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_8_3 : Dense20967.Λ 39 12 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (15:Fin 24)) (Fin.castAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_8_4 : Dense20967.Λ 39 19 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (15:Fin 24)) (Fin.castAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_8_5 : Dense20967.Λ 39 25 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (15:Fin 24)) (Fin.natAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_8_6 : Dense20967.Λ 39 29 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (15:Fin 24)) (Fin.natAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_8_7 : Dense20967.Λ 39 34 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (15:Fin 24)) (Fin.natAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_8_8 : Dense20967.Λ 39 39 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (15:Fin 24)) (Fin.natAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_8_9 : Dense20967.Λ 39 44 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (15:Fin 24)) (Fin.natAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_15, g2_15, g3_15, g4_15, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_9_0 : Dense20967.Λ 44 2 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_9_1 : Dense20967.Λ 44 4 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_9_2 : Dense20967.Λ 44 11 = (-1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_9_3 : Dense20967.Λ 44 12 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_9_4 : Dense20967.Λ 44 19 = (-1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_9_5 : Dense20967.Λ 44 25 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_9_6 : Dense20967.Λ 44 29 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_9_7 : Dense20967.Λ 44 34 = (-1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_9_8 : Dense20967.Λ 44 39 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem lam2_9_9 : Dense20967.Λ 44 44 = (3 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [g1_20, g2_20, g3_20, g4_20, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

end Dense20Constants967
