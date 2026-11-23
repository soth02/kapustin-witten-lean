import Dense01Defs656
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557DenseRows01Polynomial275
theorem g_0 (c : Fin 24) : G 0 c = 0 := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_1 (c : Fin 24) : G 1 c = (if c = 2 then -1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_2 (c : Fin 24) : G 2 c = (if c = 1 then 1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_3 (c : Fin 24) : G 3 c = 0 := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_4 (c : Fin 24) : G 4 c = (if c = 5 then -1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_5 (c : Fin 24) : G 5 c = (if c = 4 then 1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_6 (c : Fin 24) : G 6 c = (if c = 21 then 1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_7 (c : Fin 24) : G 7 c = (if c = 8 then -1 else 0) + (if c = 22 then 1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_8 (c : Fin 24) : G 8 c = (if c = 7 then 1 else 0) + (if c = 23 then 1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_9 (c : Fin 24) : G 9 c = (if c = 18 then -1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_10 (c : Fin 24) : G 10 c = (if c = 11 then -1 else 0) + (if c = 19 then -1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_11 (c : Fin 24) : G 11 c = (if c = 10 then 1 else 0) + (if c = 20 then -1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_12 (c : Fin 24) : G 12 c = 0 := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_13 (c : Fin 24) : G 13 c = (if c = 14 then -1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_14 (c : Fin 24) : G 14 c = (if c = 13 then 1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_15 (c : Fin 24) : G 15 c = 0 := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_16 (c : Fin 24) : G 16 c = (if c = 17 then -1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_17 (c : Fin 24) : G 17 c = (if c = 16 then 1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_18 (c : Fin 24) : G 18 c = (if c = 9 then 1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_19 (c : Fin 24) : G 19 c = (if c = 10 then 1 else 0) + (if c = 20 then -1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_20 (c : Fin 24) : G 20 c = (if c = 11 then 1 else 0) + (if c = 19 then 1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_21 (c : Fin 24) : G 21 c = (if c = 6 then -1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_22 (c : Fin 24) : G 22 c = (if c = 7 then -1 else 0) + (if c = 23 then -1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g_23 (c : Fin 24) : G 23 c = (if c = 8 then -1 else 0) + (if c = 22 then 1 else 0) := by
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, G, CPhysUnitLambda145.j_table, kr, slot, fibre, L, adT, Matrix.one_apply]
theorem g2_0 (c : Fin 24) : (G * G) 0 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [g_0, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem g2_1 (c : Fin 24) : (G * G) 1 c = (if c = 1 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_1, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2]
theorem g2_2 (c : Fin 24) : (G * G) 2 c = (if c = 2 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_2, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1]
theorem g2_3 (c : Fin 24) : (G * G) 3 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [g_3, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem g2_4 (c : Fin 24) : (G * G) 4 c = (if c = 4 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_4, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5]
theorem g2_5 (c : Fin 24) : (G * G) 5 c = (if c = 5 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_5, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4]
theorem g2_6 (c : Fin 24) : (G * G) 6 c = (if c = 6 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_6, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_21]
theorem g2_7 (c : Fin 24) : (G * G) 7 c = (if c = 7 then -2 else 0) + (if c = 23 then -2 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_7, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_8, g_22]
theorem g2_8 (c : Fin 24) : (G * G) 8 c = (if c = 8 then -2 else 0) + (if c = 22 then 2 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_8, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_7, g_23]
theorem g2_9 (c : Fin 24) : (G * G) 9 c = (if c = 9 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_9, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_18]
theorem g2_10 (c : Fin 24) : (G * G) 10 c = (if c = 10 then -2 else 0) + (if c = 20 then 2 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_10, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g_19]
theorem g2_11 (c : Fin 24) : (G * G) 11 c = (if c = 11 then -2 else 0) + (if c = 19 then -2 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_11, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g_20]
theorem g2_12 (c : Fin 24) : (G * G) 12 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [g_12, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem g2_13 (c : Fin 24) : (G * G) 13 c = (if c = 13 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_13, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_14]
theorem g2_14 (c : Fin 24) : (G * G) 14 c = (if c = 14 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_14, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_13]
theorem g2_15 (c : Fin 24) : (G * G) 15 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [g_15, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem g2_16 (c : Fin 24) : (G * G) 16 c = (if c = 16 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_16, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_17]
theorem g2_17 (c : Fin 24) : (G * G) 17 c = (if c = 17 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_17, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_16]
theorem g2_18 (c : Fin 24) : (G * G) 18 c = (if c = 18 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_18, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_9]
theorem g2_19 (c : Fin 24) : (G * G) 19 c = (if c = 11 then -2 else 0) + (if c = 19 then -2 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_19, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g_20]
theorem g2_20 (c : Fin 24) : (G * G) 20 c = (if c = 10 then 2 else 0) + (if c = 20 then -2 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_20, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g_19]
theorem g2_21 (c : Fin 24) : (G * G) 21 c = (if c = 21 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_21, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_6]
theorem g2_22 (c : Fin 24) : (G * G) 22 c = (if c = 8 then 2 else 0) + (if c = 22 then -2 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_22, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_7, g_23]
theorem g2_23 (c : Fin 24) : (G * G) 23 c = (if c = 7 then -2 else 0) + (if c = 23 then -2 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g_23, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_8, g_22]
theorem g3_0 (c : Fin 24) : ((G * G) * G) 0 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [g2_0, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem g3_1 (c : Fin 24) : ((G * G) * G) 1 c = (if c = 2 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_1, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1]
theorem g3_2 (c : Fin 24) : ((G * G) * G) 2 c = (if c = 1 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_2, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2]
theorem g3_3 (c : Fin 24) : ((G * G) * G) 3 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [g2_3, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem g3_4 (c : Fin 24) : ((G * G) * G) 4 c = (if c = 5 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_4, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4]
theorem g3_5 (c : Fin 24) : ((G * G) * G) 5 c = (if c = 4 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_5, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5]
theorem g3_6 (c : Fin 24) : ((G * G) * G) 6 c = (if c = 21 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_6, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_6]
theorem g3_7 (c : Fin 24) : ((G * G) * G) 7 c = (if c = 8 then 4 else 0) + (if c = 22 then -4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_7, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_7, g_23]
theorem g3_8 (c : Fin 24) : ((G * G) * G) 8 c = (if c = 7 then -4 else 0) + (if c = 23 then -4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_8, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_8, g_22]
theorem g3_9 (c : Fin 24) : ((G * G) * G) 9 c = (if c = 18 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_9, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_9]
theorem g3_10 (c : Fin 24) : ((G * G) * G) 10 c = (if c = 11 then 4 else 0) + (if c = 19 then 4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_10, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g_20]
theorem g3_11 (c : Fin 24) : ((G * G) * G) 11 c = (if c = 10 then -4 else 0) + (if c = 20 then 4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_11, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g_19]
theorem g3_12 (c : Fin 24) : ((G * G) * G) 12 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [g2_12, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem g3_13 (c : Fin 24) : ((G * G) * G) 13 c = (if c = 14 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_13, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_13]
theorem g3_14 (c : Fin 24) : ((G * G) * G) 14 c = (if c = 13 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_14, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_14]
theorem g3_15 (c : Fin 24) : ((G * G) * G) 15 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [g2_15, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem g3_16 (c : Fin 24) : ((G * G) * G) 16 c = (if c = 17 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_16, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_16]
theorem g3_17 (c : Fin 24) : ((G * G) * G) 17 c = (if c = 16 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_17, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_17]
theorem g3_18 (c : Fin 24) : ((G * G) * G) 18 c = (if c = 9 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_18, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_18]
theorem g3_19 (c : Fin 24) : ((G * G) * G) 19 c = (if c = 10 then -4 else 0) + (if c = 20 then 4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_19, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g_19]
theorem g3_20 (c : Fin 24) : ((G * G) * G) 20 c = (if c = 11 then -4 else 0) + (if c = 19 then -4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_20, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g_20]
theorem g3_21 (c : Fin 24) : ((G * G) * G) 21 c = (if c = 6 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_21, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_21]
theorem g3_22 (c : Fin 24) : ((G * G) * G) 22 c = (if c = 7 then 4 else 0) + (if c = 23 then 4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_22, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_8, g_22]
theorem g3_23 (c : Fin 24) : ((G * G) * G) 23 c = (if c = 8 then 4 else 0) + (if c = 22 then -4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_23, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_7, g_23]
theorem g4_0 (c : Fin 24) : ((G * G) * (G * G)) 0 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [g2_0, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem g4_1 (c : Fin 24) : ((G * G) * (G * G)) 1 c = (if c = 1 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_1, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_1]
theorem g4_2 (c : Fin 24) : ((G * G) * (G * G)) 2 c = (if c = 2 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_2, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_2]
theorem g4_3 (c : Fin 24) : ((G * G) * (G * G)) 3 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [g2_3, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem g4_4 (c : Fin 24) : ((G * G) * (G * G)) 4 c = (if c = 4 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_4, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_4]
theorem g4_5 (c : Fin 24) : ((G * G) * (G * G)) 5 c = (if c = 5 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_5, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_5]
theorem g4_6 (c : Fin 24) : ((G * G) * (G * G)) 6 c = (if c = 6 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_6, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_6]
theorem g4_7 (c : Fin 24) : ((G * G) * (G * G)) 7 c = (if c = 7 then 8 else 0) + (if c = 23 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_7, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_7, g2_23]
theorem g4_8 (c : Fin 24) : ((G * G) * (G * G)) 8 c = (if c = 8 then 8 else 0) + (if c = 22 then -8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_8, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_8, g2_22]
theorem g4_9 (c : Fin 24) : ((G * G) * (G * G)) 9 c = (if c = 9 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_9, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_9]
theorem g4_10 (c : Fin 24) : ((G * G) * (G * G)) 10 c = (if c = 10 then 8 else 0) + (if c = 20 then -8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_10, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_10, g2_20]
theorem g4_11 (c : Fin 24) : ((G * G) * (G * G)) 11 c = (if c = 11 then 8 else 0) + (if c = 19 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_11, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_11, g2_19]
theorem g4_12 (c : Fin 24) : ((G * G) * (G * G)) 12 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [g2_12, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem g4_13 (c : Fin 24) : ((G * G) * (G * G)) 13 c = (if c = 13 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_13, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_13]
theorem g4_14 (c : Fin 24) : ((G * G) * (G * G)) 14 c = (if c = 14 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_14, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_14]
theorem g4_15 (c : Fin 24) : ((G * G) * (G * G)) 15 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [g2_15, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem g4_16 (c : Fin 24) : ((G * G) * (G * G)) 16 c = (if c = 16 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_16, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_16]
theorem g4_17 (c : Fin 24) : ((G * G) * (G * G)) 17 c = (if c = 17 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_17, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_17]
theorem g4_18 (c : Fin 24) : ((G * G) * (G * G)) 18 c = (if c = 18 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_18, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_18]
theorem g4_19 (c : Fin 24) : ((G * G) * (G * G)) 19 c = (if c = 11 then 8 else 0) + (if c = 19 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_19, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_11, g2_19]
theorem g4_20 (c : Fin 24) : ((G * G) * (G * G)) 20 c = (if c = 10 then -8 else 0) + (if c = 20 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_20, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_10, g2_20]
theorem g4_21 (c : Fin 24) : ((G * G) * (G * G)) 21 c = (if c = 21 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_21, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_21]
theorem g4_22 (c : Fin 24) : ((G * G) * (G * G)) 22 c = (if c = 8 then -8 else 0) + (if c = 22 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_22, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_8, g2_22]
theorem g4_23 (c : Fin 24) : ((G * G) * (G * G)) 23 c = (if c = 7 then 8 else 0) + (if c = 23 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [g2_23, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  all_goals fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g2_7, g2_23]

end CPhysUnit557DenseRows01Polynomial275
