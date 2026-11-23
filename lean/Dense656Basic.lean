import Dense656Data
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace MW43Dense18Data656
open CPhysUnit557Rows18_19Clearing272
theorem gsq_0 (j : Fin 24) : (G * G) 0 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [G_row_0]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [G_row_0, G_row_3, G_row_9, G_row_18, G_row_13, G_row_14, G_row_16, G_row_17, mul_ite]

theorem gsq_3 (j : Fin 24) : (G * G) 3 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [G_row_3]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [G_row_0, G_row_3, G_row_9, G_row_18, G_row_13, G_row_14, G_row_16, G_row_17, mul_ite]

theorem gsq_9 (j : Fin 24) : (G * G) 9 j = (if j = 9 then (-1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_9]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [G_row_0, G_row_3, G_row_9, G_row_18, G_row_13, G_row_14, G_row_16, G_row_17, mul_ite]

theorem gsq_18 (j : Fin 24) : (G * G) 18 j = (if j = 18 then (-1 : ℝ) else 0) := by
  simpa only [GG] using GG_row_18 j

theorem gsq_13 (j : Fin 24) : (G * G) 13 j = (if j = 13 then (-1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_13]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [G_row_0, G_row_3, G_row_9, G_row_18, G_row_13, G_row_14, G_row_16, G_row_17, mul_ite]

theorem gsq_14 (j : Fin 24) : (G * G) 14 j = (if j = 14 then (-1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_14]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [G_row_0, G_row_3, G_row_9, G_row_18, G_row_13, G_row_14, G_row_16, G_row_17, mul_ite]

theorem gsq_16 (j : Fin 24) : (G * G) 16 j = (if j = 16 then (-1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_16]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [G_row_0, G_row_3, G_row_9, G_row_18, G_row_13, G_row_14, G_row_16, G_row_17, mul_ite]

theorem gsq_17 (j : Fin 24) : (G * G) 17 j = (if j = 17 then (-1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_17]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [G_row_0, G_row_3, G_row_9, G_row_18, G_row_13, G_row_14, G_row_16, G_row_17, mul_ite]

theorem gcube_0 (j : Fin 24) : ((G * G) * G) 0 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [gsq_0]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [G_row_0, G_row_3, G_row_9, G_row_18, G_row_13, G_row_14, G_row_16, G_row_17, mul_ite]

theorem gcube_3 (j : Fin 24) : ((G * G) * G) 3 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [gsq_3]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [G_row_0, G_row_3, G_row_9, G_row_18, G_row_13, G_row_14, G_row_16, G_row_17, mul_ite]

theorem gcube_9 (j : Fin 24) : ((G * G) * G) 9 j = (if j = 18 then (1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [gsq_9]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [G_row_0, G_row_3, G_row_9, G_row_18, G_row_13, G_row_14, G_row_16, G_row_17, mul_ite]

theorem gcube_18 (j : Fin 24) : ((G * G) * G) 18 j = (if j = 9 then (-1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [gsq_18]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [G_row_0, G_row_3, G_row_9, G_row_18, G_row_13, G_row_14, G_row_16, G_row_17, mul_ite]

theorem gcube_13 (j : Fin 24) : ((G * G) * G) 13 j = (if j = 14 then (1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [gsq_13]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [G_row_0, G_row_3, G_row_9, G_row_18, G_row_13, G_row_14, G_row_16, G_row_17, mul_ite]

theorem gcube_14 (j : Fin 24) : ((G * G) * G) 14 j = (if j = 13 then (-1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [gsq_14]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [G_row_0, G_row_3, G_row_9, G_row_18, G_row_13, G_row_14, G_row_16, G_row_17, mul_ite]

theorem gcube_16 (j : Fin 24) : ((G * G) * G) 16 j = (if j = 17 then (1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [gsq_16]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [G_row_0, G_row_3, G_row_9, G_row_18, G_row_13, G_row_14, G_row_16, G_row_17, mul_ite]

theorem gcube_17 (j : Fin 24) : ((G * G) * G) 17 j = (if j = 16 then (-1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [gsq_17]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [G_row_0, G_row_3, G_row_9, G_row_18, G_row_13, G_row_14, G_row_16, G_row_17, mul_ite]

theorem gfour_0 (j : Fin 24) : ((G * G) * (G * G)) 0 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [gsq_0]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [gsq_0, mul_ite]

theorem gfour_3 (j : Fin 24) : ((G * G) * (G * G)) 3 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [gsq_3]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [gsq_3, mul_ite]

theorem gfour_9 (j : Fin 24) : ((G * G) * (G * G)) 9 j = (if j = 9 then (1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [gsq_9]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [gsq_9, mul_ite]

theorem gfour_18 (j : Fin 24) : ((G * G) * (G * G)) 18 j = (if j = 18 then (1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [gsq_18]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [gsq_18, mul_ite]

theorem gfour_13 (j : Fin 24) : ((G * G) * (G * G)) 13 j = (if j = 13 then (1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [gsq_13]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [gsq_13, mul_ite]

theorem gfour_14 (j : Fin 24) : ((G * G) * (G * G)) 14 j = (if j = 14 then (1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [gsq_14]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [gsq_14, mul_ite]

theorem gfour_16 (j : Fin 24) : ((G * G) * (G * G)) 16 j = (if j = 16 then (1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [gsq_16]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [gsq_16, mul_ite]

theorem gfour_17 (j : Fin 24) : ((G * G) * (G * G)) 17 j = (if j = 17 then (1 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [gsq_17]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [gsq_17, mul_ite]

end MW43Dense18Data656
