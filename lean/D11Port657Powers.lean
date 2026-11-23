import D11Port657Data
open KWCPhys363
open scoped Matrix BigOperators
set_option autoImplicit false
namespace CPhysUnit557DenseRows11Polynomial657
open CPhysUnit557Rows10_11Clearing272
theorem gg_1 (c : Fin 24) : (G * G) 1 c = (if c = 1 then (-1) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_1]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_2]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gg_2 (c : Fin 24) : (G * G) 2 c = (if c = 2 then (-1) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_2]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_1]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gg_4 (c : Fin 24) : (G * G) 4 c = (if c = 4 then (-1) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_4]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_5]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gg_5 (c : Fin 24) : (G * G) 5 c = (if c = 5 then (-1) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_5]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_4]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gg_10 (c : Fin 24) : (G * G) 10 c = (if c = 10 then (-2) else 0) + (if c = 20 then 2 else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_10]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_11, G_row_19]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gg_11 (c : Fin 24) : (G * G) 11 c = (if c = 11 then (-2) else 0) + (if c = 19 then (-2) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_10, G_row_20]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gg_12 (c : Fin 24) : (G * G) 12 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [G_row_12]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gg_15 (c : Fin 24) : (G * G) 15 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [G_row_15]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gg_19 (c : Fin 24) : (G * G) 19 c = (if c = 11 then (-2) else 0) + (if c = 19 then (-2) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_19]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_10, G_row_20]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gg_20 (c : Fin 24) : (G * G) 20 c = (if c = 10 then 2 else 0) + (if c = 20 then (-2) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_11, G_row_19]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem ggg_1 (c : Fin 24) : ((G * G) * G) 1 c = (if c = 2 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_1]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_1]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem ggg_2 (c : Fin 24) : ((G * G) * G) 2 c = (if c = 1 then (-1) else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_2]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_2]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem ggg_4 (c : Fin 24) : ((G * G) * G) 4 c = (if c = 5 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_4]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_4]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem ggg_5 (c : Fin 24) : ((G * G) * G) 5 c = (if c = 4 then (-1) else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_5]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_5]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem ggg_10 (c : Fin 24) : ((G * G) * G) 10 c = (if c = 11 then 4 else 0) + (if c = 19 then 4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_10]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_10, G_row_20]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem ggg_11 (c : Fin 24) : ((G * G) * G) 11 c = (if c = 10 then (-4) else 0) + (if c = 20 then 4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_11, G_row_19]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem ggg_12 (c : Fin 24) : ((G * G) * G) 12 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [gg_12]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem ggg_15 (c : Fin 24) : ((G * G) * G) 15 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [gg_15]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem ggg_19 (c : Fin 24) : ((G * G) * G) 19 c = (if c = 10 then (-4) else 0) + (if c = 20 then 4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_19]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_11, G_row_19]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem ggg_20 (c : Fin 24) : ((G * G) * G) 20 c = (if c = 11 then (-4) else 0) + (if c = 19 then (-4) else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [G_row_10, G_row_20]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gggg_1 (c : Fin 24) : ((G * G) * (G * G)) 1 c = (if c = 1 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_1]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [gg_1]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gggg_2 (c : Fin 24) : ((G * G) * (G * G)) 2 c = (if c = 2 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_2]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [gg_2]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gggg_4 (c : Fin 24) : ((G * G) * (G * G)) 4 c = (if c = 4 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_4]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [gg_4]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gggg_5 (c : Fin 24) : ((G * G) * (G * G)) 5 c = (if c = 5 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_5]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [gg_5]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gggg_10 (c : Fin 24) : ((G * G) * (G * G)) 10 c = (if c = 10 then 8 else 0) + (if c = 20 then (-8) else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_10]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [gg_10, gg_20]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gggg_11 (c : Fin 24) : ((G * G) * (G * G)) 11 c = (if c = 11 then 8 else 0) + (if c = 19 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [gg_11, gg_19]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gggg_12 (c : Fin 24) : ((G * G) * (G * G)) 12 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [gg_12]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gggg_15 (c : Fin 24) : ((G * G) * (G * G)) 15 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [gg_15]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gggg_19 (c : Fin 24) : ((G * G) * (G * G)) 19 c = (if c = 11 then 8 else 0) + (if c = 19 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_19]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [gg_11, gg_19]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
theorem gggg_20 (c : Fin 24) : ((G * G) * (G * G)) 20 c = (if c = 10 then (-8) else 0) + (if c = 20 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [gg_10, gg_20]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]
end CPhysUnit557DenseRows11Polynomial657
