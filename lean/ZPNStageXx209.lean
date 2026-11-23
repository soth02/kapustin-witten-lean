import ZPNDefs209
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
namespace ZPN209
theorem xx_row_0 (h r : ℝ) (j : Fin 24) : xx h r 0 j = tab_xx h r 0 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_1 (h r : ℝ) (j : Fin 24) : xx h r 1 j = tab_xx h r 1 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_2 (h r : ℝ) (j : Fin 24) : xx h r 2 j = tab_xx h r 2 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_3 (h r : ℝ) (j : Fin 24) : xx h r 3 j = tab_xx h r 3 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_4 (h r : ℝ) (j : Fin 24) : xx h r 4 j = tab_xx h r 4 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_5 (h r : ℝ) (j : Fin 24) : xx h r 5 j = tab_xx h r 5 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_6 (h r : ℝ) (j : Fin 24) : xx h r 6 j = tab_xx h r 6 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_7 (h r : ℝ) (j : Fin 24) : xx h r 7 j = tab_xx h r 7 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_8 (h r : ℝ) (j : Fin 24) : xx h r 8 j = tab_xx h r 8 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_9 (h r : ℝ) (j : Fin 24) : xx h r 9 j = tab_xx h r 9 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_10 (h r : ℝ) (j : Fin 24) : xx h r 10 j = tab_xx h r 10 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_11 (h r : ℝ) (j : Fin 24) : xx h r 11 j = tab_xx h r 11 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_12 (h r : ℝ) (j : Fin 24) : xx h r 12 j = tab_xx h r 12 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_13 (h r : ℝ) (j : Fin 24) : xx h r 13 j = tab_xx h r 13 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_14 (h r : ℝ) (j : Fin 24) : xx h r 14 j = tab_xx h r 14 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_15 (h r : ℝ) (j : Fin 24) : xx h r 15 j = tab_xx h r 15 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_16 (h r : ℝ) (j : Fin 24) : xx h r 16 j = tab_xx h r 16 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_17 (h r : ℝ) (j : Fin 24) : xx h r 17 j = tab_xx h r 17 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_18 (h r : ℝ) (j : Fin 24) : xx h r 18 j = tab_xx h r 18 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_19 (h r : ℝ) (j : Fin 24) : xx h r 19 j = tab_xx h r 19 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_20 (h r : ℝ) (j : Fin 24) : xx h r 20 j = tab_xx h r 20 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_21 (h r : ℝ) (j : Fin 24) : xx h r 21 j = tab_xx h r 21 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_22 (h r : ℝ) (j : Fin 24) : xx h r 22 j = tab_xx h r 22 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
theorem xx_row_23 (h r : ℝ) (j : Fin 24) : xx h r 23 j = tab_xx h r 23 j := by
  unfold xx
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, tab_xx, tab_xx_row0, tab_xx_row1, tab_xx_row2, tab_xx_row3, tab_xx_row4, tab_xx_row5, tab_xx_row6, tab_xx_row7, tab_xx_row8, tab_xx_row9, tab_xx_row10, tab_xx_row11, tab_xx_row12, tab_xx_row13, tab_xx_row14, tab_xx_row15, tab_xx_row16, tab_xx_row17, tab_xx_row18, tab_xx_row19, tab_xx_row20, tab_xx_row21, tab_xx_row22, tab_xx_row23, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.coe_ofNat_eq_mod]
end ZPN209
