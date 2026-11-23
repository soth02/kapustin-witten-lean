import Dense10Data656
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363 CPhysUnit557Rows10_11Clearing272 CPhysUnit557ModeBlockCompression275
open scoped Matrix BigOperators
namespace CPhysUnit557Dense10Polynomial656

theorem gg_1 (j : Fin 24) : (G * G) 1 j = (if j = 1 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_1]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem gg_2 (j : Fin 24) : (G * G) 2 j = (if j = 2 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_2]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem gg_4 (j : Fin 24) : (G * G) 4 j = (if j = 4 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_4]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_5]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem gg_5 (j : Fin 24) : (G * G) 5 j = (if j = 5 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_5]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_4]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem gg_10 (j : Fin 24) : (G * G) 10 j = (if j = 10 then -2 else 0) + (if j = 20 then 2 else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_10]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_11, G_row_19]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem gg_11 (j : Fin 24) : (G * G) 11 j = (if j = 11 then -2 else 0) + (if j = 19 then -2 else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_10, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem gg_12 (j : Fin 24) : (G * G) 12 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [G_row_12]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [zero_add]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem gg_15 (j : Fin 24) : (G * G) 15 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [G_row_15]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [zero_add]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem gg_19 (j : Fin 24) : (G * G) 19 j = (if j = 11 then -2 else 0) + (if j = 19 then -2 else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_19]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_10, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem gg_20 (j : Fin 24) : (G * G) 20 j = (if j = 10 then 2 else 0) + (if j = 20 then -2 else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_11, G_row_19]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem ggg_1 (j : Fin 24) : ((G * G) * G) 1 j = (if j = 2 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_1]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_1]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem ggg_2 (j : Fin 24) : ((G * G) * G) 2 j = (if j = 1 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_2]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem ggg_4 (j : Fin 24) : ((G * G) * G) 4 j = (if j = 5 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_4]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_4]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem ggg_5 (j : Fin 24) : ((G * G) * G) 5 j = (if j = 4 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_5]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_5]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem ggg_10 (j : Fin 24) : ((G * G) * G) 10 j = (if j = 11 then 4 else 0) + (if j = 19 then 4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_10]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_10, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem ggg_11 (j : Fin 24) : ((G * G) * G) 11 j = (if j = 10 then -4 else 0) + (if j = 20 then 4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_11, G_row_19]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem ggg_12 (j : Fin 24) : ((G * G) * G) 12 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [gg_12]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [zero_add]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem ggg_15 (j : Fin 24) : ((G * G) * G) 15 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [gg_15]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [zero_add]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem ggg_19 (j : Fin 24) : ((G * G) * G) 19 j = (if j = 10 then -4 else 0) + (if j = 20 then 4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_19]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_11, G_row_19]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem ggg_20 (j : Fin 24) : ((G * G) * G) 20 j = (if j = 11 then -4 else 0) + (if j = 19 then -4 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [G_row_10, G_row_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem g4_1 (j : Fin 24) : ((G * G) * (G * G)) 1 j = (if j = 1 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_1]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [gg_1]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem g4_2 (j : Fin 24) : ((G * G) * (G * G)) 2 j = (if j = 2 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_2]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [gg_2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem g4_4 (j : Fin 24) : ((G * G) * (G * G)) 4 j = (if j = 4 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_4]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [gg_4]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem g4_5 (j : Fin 24) : ((G * G) * (G * G)) 5 j = (if j = 5 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_5]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [gg_5]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem g4_10 (j : Fin 24) : ((G * G) * (G * G)) 10 j = (if j = 10 then 8 else 0) + (if j = 20 then -8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_10]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [gg_10, gg_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem g4_11 (j : Fin 24) : ((G * G) * (G * G)) 11 j = (if j = 11 then 8 else 0) + (if j = 19 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_11]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [gg_11, gg_19]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem g4_12 (j : Fin 24) : ((G * G) * (G * G)) 12 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [gg_12]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [zero_add]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem g4_15 (j : Fin 24) : ((G * G) * (G * G)) 15 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [gg_15]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [zero_add]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem g4_19 (j : Fin 24) : ((G * G) * (G * G)) 19 j = (if j = 11 then 8 else 0) + (if j = 19 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_19]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [gg_11, gg_19]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem g4_20 (j : Fin 24) : ((G * G) * (G * G)) 20 j = (if j = 10 then -8 else 0) + (if j = 20 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_20]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try simp only [gg_10, gg_20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_1 (j : Fin 48) : Λ 1 j = (if j = 1 then 1 else 0) + (if j = 26 then -1 else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_rr, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ri, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_25 (j : Fin 48) : Λ 25 j = (if j = 2 then 1 else 0) + (if j = 25 then 1 else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ir, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ii, gg_1, ggg_1, g4_1, G_row_1]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_2 (j : Fin 48) : Λ 2 j = (if j = 2 then 1 else 0) + (if j = 25 then 1 else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_rr, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ri, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_26 (j : Fin 48) : Λ 26 j = (if j = 1 then -1 else 0) + (if j = 26 then 1 else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ir, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ii, gg_2, ggg_2, g4_2, G_row_2]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_4 (j : Fin 48) : Λ 4 j = (if j = 4 then 1 else 0) + (if j = 29 then -1 else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_rr, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ri, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_28 (j : Fin 48) : Λ 28 j = (if j = 5 then 1 else 0) + (if j = 28 then 1 else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ir, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ii, gg_4, ggg_4, g4_4, G_row_4]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_5 (j : Fin 48) : Λ 5 j = (if j = 5 then 1 else 0) + (if j = 28 then 1 else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_rr, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ri, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_29 (j : Fin 48) : Λ 29 j = (if j = 4 then -1 else 0) + (if j = 29 then 1 else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ir, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ii, gg_5, ggg_5, g4_5, G_row_5]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_10 (j : Fin 48) : Λ 10 j = (if j = 10 then (3 / 2 : ℝ) else 0) + (if j = 20 then (-1 / 2 : ℝ) else 0) + (if j = 35 then (-1 / 2 : ℝ) else 0) + (if j = 43 then (-1 / 2 : ℝ) else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_rr, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ri, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_34 (j : Fin 48) : Λ 34 j = (if j = 11 then (1 / 2 : ℝ) else 0) + (if j = 19 then (1 / 2 : ℝ) else 0) + (if j = 34 then (3 / 2 : ℝ) else 0) + (if j = 44 then (-1 / 2 : ℝ) else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ir, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ii, gg_10, ggg_10, g4_10, G_row_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_11 (j : Fin 48) : Λ 11 j = (if j = 11 then (3 / 2 : ℝ) else 0) + (if j = 19 then (1 / 2 : ℝ) else 0) + (if j = 34 then (1 / 2 : ℝ) else 0) + (if j = 44 then (-1 / 2 : ℝ) else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_rr, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ri, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_35 (j : Fin 48) : Λ 35 j = (if j = 10 then (-1 / 2 : ℝ) else 0) + (if j = 20 then (1 / 2 : ℝ) else 0) + (if j = 35 then (3 / 2 : ℝ) else 0) + (if j = 43 then (1 / 2 : ℝ) else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ir, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ii, gg_11, ggg_11, g4_11, G_row_11]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_12 (j : Fin 48) : Λ 12 j = (if j = 12 then 1 else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_rr, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ri, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_36 (j : Fin 48) : Λ 36 j = (if j = 36 then 1 else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ir, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ii, gg_12, ggg_12, g4_12, G_row_12]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_15 (j : Fin 48) : Λ 15 j = (if j = 15 then 1 else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_rr, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ri, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_39 (j : Fin 48) : Λ 39 j = (if j = 39 then 1 else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ir, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ii, gg_15, ggg_15, g4_15, G_row_15]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_19 (j : Fin 48) : Λ 19 j = (if j = 11 then (1 / 2 : ℝ) else 0) + (if j = 19 then (3 / 2 : ℝ) else 0) + (if j = 34 then (1 / 2 : ℝ) else 0) + (if j = 44 then (-1 / 2 : ℝ) else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_rr, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ri, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_43 (j : Fin 48) : Λ 43 j = (if j = 10 then (-1 / 2 : ℝ) else 0) + (if j = 20 then (1 / 2 : ℝ) else 0) + (if j = 35 then (1 / 2 : ℝ) else 0) + (if j = 43 then (3 / 2 : ℝ) else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ir, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ii, gg_19, ggg_19, g4_19, G_row_19]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_20 (j : Fin 48) : Λ 20 j = (if j = 10 then (-1 / 2 : ℝ) else 0) + (if j = 20 then (3 / 2 : ℝ) else 0) + (if j = 35 then (1 / 2 : ℝ) else 0) + (if j = 43 then (1 / 2 : ℝ) else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_rr, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ri, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_44 (j : Fin 48) : Λ 44 j = (if j = 11 then (-1 / 2 : ℝ) else 0) + (if j = 19 then (-1 / 2 : ℝ) else 0) + (if j = 34 then (-1 / 2 : ℝ) else 0) + (if j = 44 then (3 / 2 : ℝ) else 0) := by
  fin_cases j
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ir, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    simp only [lambda_ii, gg_20, ggg_20, g4_20, G_row_20]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

end CPhysUnit557Dense10Polynomial656
