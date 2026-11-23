import Dense12Data
set_option autoImplicit false
open KWCPhys363 CPhysUnit557Rows12_13Clearing272Core CPhysUnit557ModeBlockCompression275
open scoped Matrix BigOperators
namespace Dense12
theorem GG_row_1 (j : Fin 24) : (G * G) 1 j = (if j = 1 then (-1 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [G_row_1]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GG_row_2 (j : Fin 24) : (G * G) 2 j = (if j = 2 then (-1 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [G_row_2]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GG_row_4 (j : Fin 24) : (G * G) 4 j = (if j = 4 then (-1 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [G_row_4]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GG_row_5 (j : Fin 24) : (G * G) 5 j = (if j = 5 then (-1 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [G_row_5]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GG_row_10 (j : Fin 24) : (G * G) 10 j = (if j = 10 then (-2 / 1 : ℝ) else 0) + (if j = 20 then (2 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [G_row_10]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GG_row_11 (j : Fin 24) : (G * G) 11 j = (if j = 11 then (-2 / 1 : ℝ) else 0) + (if j = 19 then (-2 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [G_row_11]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GG_row_12 (j : Fin 24) : (G * G) 12 j = 0 := by
  rw [Matrix.mul_apply]
  try simp only [G_row_12]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GG_row_15 (j : Fin 24) : (G * G) 15 j = 0 := by
  rw [Matrix.mul_apply]
  try simp only [G_row_15]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GG_row_19 (j : Fin 24) : (G * G) 19 j = (if j = 11 then (-2 / 1 : ℝ) else 0) + (if j = 19 then (-2 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [G_row_19]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GG_row_20 (j : Fin 24) : (G * G) 20 j = (if j = 10 then (2 / 1 : ℝ) else 0) + (if j = 20 then (-2 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [G_row_20]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGG_row_1 (j : Fin 24) : ((G * G) * G) 1 j = (if j = 2 then (1 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_1]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGG_row_2 (j : Fin 24) : ((G * G) * G) 2 j = (if j = 1 then (-1 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_2]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGG_row_4 (j : Fin 24) : ((G * G) * G) 4 j = (if j = 5 then (1 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_4]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGG_row_5 (j : Fin 24) : ((G * G) * G) 5 j = (if j = 4 then (-1 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_5]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGG_row_10 (j : Fin 24) : ((G * G) * G) 10 j = (if j = 11 then (4 / 1 : ℝ) else 0) + (if j = 19 then (4 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_10]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGG_row_11 (j : Fin 24) : ((G * G) * G) 11 j = (if j = 10 then (-4 / 1 : ℝ) else 0) + (if j = 20 then (4 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_11]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGG_row_12 (j : Fin 24) : ((G * G) * G) 12 j = 0 := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_12]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGG_row_15 (j : Fin 24) : ((G * G) * G) 15 j = 0 := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_15]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGG_row_19 (j : Fin 24) : ((G * G) * G) 19 j = (if j = 10 then (-4 / 1 : ℝ) else 0) + (if j = 20 then (4 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_19]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGG_row_20 (j : Fin 24) : ((G * G) * G) 20 j = (if j = 11 then (-4 / 1 : ℝ) else 0) + (if j = 19 then (-4 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_20]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1, G_row_2, G_row_4, G_row_5, G_row_10, G_row_11, G_row_12, G_row_15, G_row_19, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGGG_row_1 (j : Fin 24) : ((G * G) * (G * G)) 1 j = (if j = 1 then (1 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_1]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [GG_row_1, GG_row_2, GG_row_4, GG_row_5, GG_row_10, GG_row_11, GG_row_12, GG_row_15, GG_row_19, GG_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGGG_row_2 (j : Fin 24) : ((G * G) * (G * G)) 2 j = (if j = 2 then (1 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_2]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [GG_row_1, GG_row_2, GG_row_4, GG_row_5, GG_row_10, GG_row_11, GG_row_12, GG_row_15, GG_row_19, GG_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGGG_row_4 (j : Fin 24) : ((G * G) * (G * G)) 4 j = (if j = 4 then (1 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_4]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [GG_row_1, GG_row_2, GG_row_4, GG_row_5, GG_row_10, GG_row_11, GG_row_12, GG_row_15, GG_row_19, GG_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGGG_row_5 (j : Fin 24) : ((G * G) * (G * G)) 5 j = (if j = 5 then (1 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_5]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [GG_row_1, GG_row_2, GG_row_4, GG_row_5, GG_row_10, GG_row_11, GG_row_12, GG_row_15, GG_row_19, GG_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGGG_row_10 (j : Fin 24) : ((G * G) * (G * G)) 10 j = (if j = 10 then (8 / 1 : ℝ) else 0) + (if j = 20 then (-8 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_10]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [GG_row_1, GG_row_2, GG_row_4, GG_row_5, GG_row_10, GG_row_11, GG_row_12, GG_row_15, GG_row_19, GG_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGGG_row_11 (j : Fin 24) : ((G * G) * (G * G)) 11 j = (if j = 11 then (8 / 1 : ℝ) else 0) + (if j = 19 then (8 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_11]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [GG_row_1, GG_row_2, GG_row_4, GG_row_5, GG_row_10, GG_row_11, GG_row_12, GG_row_15, GG_row_19, GG_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGGG_row_12 (j : Fin 24) : ((G * G) * (G * G)) 12 j = 0 := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_12]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [GG_row_1, GG_row_2, GG_row_4, GG_row_5, GG_row_10, GG_row_11, GG_row_12, GG_row_15, GG_row_19, GG_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGGG_row_15 (j : Fin 24) : ((G * G) * (G * G)) 15 j = 0 := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_15]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [GG_row_1, GG_row_2, GG_row_4, GG_row_5, GG_row_10, GG_row_11, GG_row_12, GG_row_15, GG_row_19, GG_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGGG_row_19 (j : Fin 24) : ((G * G) * (G * G)) 19 j = (if j = 11 then (8 / 1 : ℝ) else 0) + (if j = 19 then (8 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_19]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [GG_row_1, GG_row_2, GG_row_4, GG_row_5, GG_row_10, GG_row_11, GG_row_12, GG_row_15, GG_row_19, GG_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem GGGG_row_20 (j : Fin 24) : ((G * G) * (G * G)) 20 j = (if j = 10 then (-8 / 1 : ℝ) else 0) + (if j = 20 then (8 / 1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  try simp only [GG_row_20]
  try simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [GG_row_1, GG_row_2, GG_row_4, GG_row_5, GG_row_10, GG_row_11, GG_row_12, GG_row_15, GG_row_19, GG_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_1 (j : Fin (24 + 24)) : Λ 1 j = (if j = 1 then (1 / 1 : ℝ) else 0) + (if j = 26 then (-1 / 1 : ℝ) else 0) := by
  change Λ (Fin.castAdd 24 (1 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_rr, GG_row_1, GGG_row_1, GGGG_row_1, G_row_1]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ri, GG_row_1, GGG_row_1, GGGG_row_1, G_row_1]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_2 (j : Fin (24 + 24)) : Λ 2 j = (if j = 2 then (1 / 1 : ℝ) else 0) + (if j = 25 then (1 / 1 : ℝ) else 0) := by
  change Λ (Fin.castAdd 24 (2 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_rr, GG_row_2, GGG_row_2, GGGG_row_2, G_row_2]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ri, GG_row_2, GGG_row_2, GGGG_row_2, G_row_2]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_4 (j : Fin (24 + 24)) : Λ 4 j = (if j = 4 then (1 / 1 : ℝ) else 0) + (if j = 29 then (-1 / 1 : ℝ) else 0) := by
  change Λ (Fin.castAdd 24 (4 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_rr, GG_row_4, GGG_row_4, GGGG_row_4, G_row_4]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ri, GG_row_4, GGG_row_4, GGGG_row_4, G_row_4]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_5 (j : Fin (24 + 24)) : Λ 5 j = (if j = 5 then (1 / 1 : ℝ) else 0) + (if j = 28 then (1 / 1 : ℝ) else 0) := by
  change Λ (Fin.castAdd 24 (5 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_rr, GG_row_5, GGG_row_5, GGGG_row_5, G_row_5]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ri, GG_row_5, GGG_row_5, GGGG_row_5, G_row_5]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_10 (j : Fin (24 + 24)) : Λ 10 j = (if j = 10 then (3 / 2 : ℝ) else 0) + (if j = 20 then (-1 / 2 : ℝ) else 0) + (if j = 35 then (-1 / 2 : ℝ) else 0) + (if j = 43 then (-1 / 2 : ℝ) else 0) := by
  change Λ (Fin.castAdd 24 (10 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_rr, GG_row_10, GGG_row_10, GGGG_row_10, G_row_10]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ri, GG_row_10, GGG_row_10, GGGG_row_10, G_row_10]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_11 (j : Fin (24 + 24)) : Λ 11 j = (if j = 11 then (3 / 2 : ℝ) else 0) + (if j = 19 then (1 / 2 : ℝ) else 0) + (if j = 34 then (1 / 2 : ℝ) else 0) + (if j = 44 then (-1 / 2 : ℝ) else 0) := by
  change Λ (Fin.castAdd 24 (11 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_rr, GG_row_11, GGG_row_11, GGGG_row_11, G_row_11]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ri, GG_row_11, GGG_row_11, GGGG_row_11, G_row_11]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_12 (j : Fin (24 + 24)) : Λ 12 j = (if j = 12 then (1 / 1 : ℝ) else 0) := by
  change Λ (Fin.castAdd 24 (12 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_rr, GG_row_12, GGG_row_12, GGGG_row_12, G_row_12]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ri, GG_row_12, GGG_row_12, GGGG_row_12, G_row_12]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_15 (j : Fin (24 + 24)) : Λ 15 j = (if j = 15 then (1 / 1 : ℝ) else 0) := by
  change Λ (Fin.castAdd 24 (15 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_rr, GG_row_15, GGG_row_15, GGGG_row_15, G_row_15]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ri, GG_row_15, GGG_row_15, GGGG_row_15, G_row_15]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_19 (j : Fin (24 + 24)) : Λ 19 j = (if j = 11 then (1 / 2 : ℝ) else 0) + (if j = 19 then (3 / 2 : ℝ) else 0) + (if j = 34 then (1 / 2 : ℝ) else 0) + (if j = 44 then (-1 / 2 : ℝ) else 0) := by
  change Λ (Fin.castAdd 24 (19 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_rr, GG_row_19, GGG_row_19, GGGG_row_19, G_row_19]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ri, GG_row_19, GGG_row_19, GGGG_row_19, G_row_19]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_20 (j : Fin (24 + 24)) : Λ 20 j = (if j = 10 then (-1 / 2 : ℝ) else 0) + (if j = 20 then (3 / 2 : ℝ) else 0) + (if j = 35 then (1 / 2 : ℝ) else 0) + (if j = 43 then (1 / 2 : ℝ) else 0) := by
  change Λ (Fin.castAdd 24 (20 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_rr, GG_row_20, GGG_row_20, GGGG_row_20, G_row_20]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ri, GG_row_20, GGG_row_20, GGGG_row_20, G_row_20]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_25 (j : Fin (24 + 24)) : Λ 25 j = (if j = 2 then (1 / 1 : ℝ) else 0) + (if j = 25 then (1 / 1 : ℝ) else 0) := by
  change Λ (Fin.natAdd 24 (1 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_ir, GG_row_1, GGG_row_1, GGGG_row_1, G_row_1]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ii, GG_row_1, GGG_row_1, GGGG_row_1, G_row_1]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_26 (j : Fin (24 + 24)) : Λ 26 j = (if j = 1 then (-1 / 1 : ℝ) else 0) + (if j = 26 then (1 / 1 : ℝ) else 0) := by
  change Λ (Fin.natAdd 24 (2 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_ir, GG_row_2, GGG_row_2, GGGG_row_2, G_row_2]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ii, GG_row_2, GGG_row_2, GGGG_row_2, G_row_2]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_28 (j : Fin (24 + 24)) : Λ 28 j = (if j = 5 then (1 / 1 : ℝ) else 0) + (if j = 28 then (1 / 1 : ℝ) else 0) := by
  change Λ (Fin.natAdd 24 (4 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_ir, GG_row_4, GGG_row_4, GGGG_row_4, G_row_4]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ii, GG_row_4, GGG_row_4, GGGG_row_4, G_row_4]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_29 (j : Fin (24 + 24)) : Λ 29 j = (if j = 4 then (-1 / 1 : ℝ) else 0) + (if j = 29 then (1 / 1 : ℝ) else 0) := by
  change Λ (Fin.natAdd 24 (5 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_ir, GG_row_5, GGG_row_5, GGGG_row_5, G_row_5]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ii, GG_row_5, GGG_row_5, GGGG_row_5, G_row_5]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_34 (j : Fin (24 + 24)) : Λ 34 j = (if j = 11 then (1 / 2 : ℝ) else 0) + (if j = 19 then (1 / 2 : ℝ) else 0) + (if j = 34 then (3 / 2 : ℝ) else 0) + (if j = 44 then (-1 / 2 : ℝ) else 0) := by
  change Λ (Fin.natAdd 24 (10 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_ir, GG_row_10, GGG_row_10, GGGG_row_10, G_row_10]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ii, GG_row_10, GGG_row_10, GGGG_row_10, G_row_10]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_35 (j : Fin (24 + 24)) : Λ 35 j = (if j = 10 then (-1 / 2 : ℝ) else 0) + (if j = 20 then (1 / 2 : ℝ) else 0) + (if j = 35 then (3 / 2 : ℝ) else 0) + (if j = 43 then (1 / 2 : ℝ) else 0) := by
  change Λ (Fin.natAdd 24 (11 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_ir, GG_row_11, GGG_row_11, GGGG_row_11, G_row_11]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ii, GG_row_11, GGG_row_11, GGGG_row_11, G_row_11]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_36 (j : Fin (24 + 24)) : Λ 36 j = (if j = 36 then (1 / 1 : ℝ) else 0) := by
  change Λ (Fin.natAdd 24 (12 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_ir, GG_row_12, GGG_row_12, GGGG_row_12, G_row_12]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ii, GG_row_12, GGG_row_12, GGGG_row_12, G_row_12]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_39 (j : Fin (24 + 24)) : Λ 39 j = (if j = 39 then (1 / 1 : ℝ) else 0) := by
  change Λ (Fin.natAdd 24 (15 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_ir, GG_row_15, GGG_row_15, GGGG_row_15, G_row_15]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ii, GG_row_15, GGG_row_15, GGGG_row_15, G_row_15]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_43 (j : Fin (24 + 24)) : Λ 43 j = (if j = 10 then (-1 / 2 : ℝ) else 0) + (if j = 20 then (1 / 2 : ℝ) else 0) + (if j = 35 then (1 / 2 : ℝ) else 0) + (if j = 43 then (3 / 2 : ℝ) else 0) := by
  change Λ (Fin.natAdd 24 (19 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_ir, GG_row_19, GGG_row_19, GGGG_row_19, G_row_19]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ii, GG_row_19, GGG_row_19, GGGG_row_19, G_row_19]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Lambda_row_44 (j : Fin (24 + 24)) : Λ 44 j = (if j = 11 then (-1 / 2 : ℝ) else 0) + (if j = 19 then (-1 / 2 : ℝ) else 0) + (if j = 34 then (-1 / 2 : ℝ) else 0) + (if j = 44 then (3 / 2 : ℝ) else 0) := by
  change Λ (Fin.natAdd 24 (20 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    try simp only [Λ, lambda_ir, GG_row_20, GGG_row_20, GGGG_row_20, G_row_20]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    try simp only [Λ, lambda_ii, GG_row_20, GGG_row_20, GGGG_row_20, G_row_20]
    fin_cases c <;> dsimp only [Matrix.cons_val] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

end Dense12