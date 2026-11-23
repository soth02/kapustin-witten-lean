import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import K016Cert
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysTail016Rows15_16Clearing240
noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT
noncomputable def T : Mat24 := Tx + Tt
noncomputable def C4 : Mat24 := T + T * T
noncomputable def C2 : Mat24 := (4 : ℝ) • Tx + (4 : ℝ) • (T * Tt + Tt * T)
noncomputable def C1 : Mat24 := (-(16 / 3 : ℝ)) • (Y * L) +
  (8 / 3 : ℝ) • (X * Tx) - (16 / 3 : ℝ) • (X * Tt) +
  (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))
noncomputable def C0 : Mat24 := (16 / 3 : ℝ) • Tt -
  (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)
theorem sum24 {α : Type*} [AddCommMonoid α] (f : Fin 24 → α) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
  simp [add_assoc, Fin.sum_univ_succ]

theorem l_row2 (j : Fin 24) : L 2 j = (if j = 1 then (1 : ℝ) else 0) := by
  change L ⟨2, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_2]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row2 (B : Mat24) (j : Fin 24) : (L * B) 2 j = (1 * B 1 j) := by
  simp [Matrix.mul_apply, l_row2, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row3 (j : Fin 24) : L 3 j = 0 := by
  change L ⟨3, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_3]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row3 (B : Mat24) (j : Fin 24) : (L * B) 3 j = 0 := by
  simp [Matrix.mul_apply, l_row3, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row4 (j : Fin 24) : L 4 j = (if j = 5 then (-1 : ℝ) else 0) := by
  change L ⟨4, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_4]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row4 (B : Mat24) (j : Fin 24) : (L * B) 4 j = (-1 * B 5 j) := by
  simp [Matrix.mul_apply, l_row4, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row12 (j : Fin 24) : L 12 j = 0 := by
  change L ⟨12, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_12]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row12 (B : Mat24) (j : Fin 24) : (L * B) 12 j = 0 := by
  simp [Matrix.mul_apply, l_row12, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row13 (j : Fin 24) : L 13 j = (if j = 14 then (-1 : ℝ) else 0) := by
  change L ⟨13, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_13]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row13 (B : Mat24) (j : Fin 24) : (L * B) 13 j = (-1 * B 14 j) := by
  simp [Matrix.mul_apply, l_row13, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row21 (j : Fin 24) : L 21 j = 0 := by
  change L ⟨21, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_21]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row21 (B : Mat24) (j : Fin 24) : (L * B) 21 j = 0 := by
  simp [Matrix.mul_apply, l_row21, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row22 (j : Fin 24) : L 22 j = (if j = 23 then (-1 : ℝ) else 0) := by
  change L ⟨22, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_22]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row22 (B : Mat24) (j : Fin 24) : (L * B) 22 j = (-1 * B 23 j) := by
  simp [Matrix.mul_apply, l_row22, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row6 (j : Fin 24) : Tt 6 j = 0 := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row06]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row6 (B : Mat24) (j : Fin 24) : (Tt * B) 6 j = 0 := by
  simp [Matrix.mul_apply, tt_row6, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row7 (j : Fin 24) : Tt 7 j = (if j = 23 then (-1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row07]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row7 (B : Mat24) (j : Fin 24) : (Tt * B) 7 j = (-1 * B 23 j) := by
  simp [Matrix.mul_apply, tt_row7, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row9 (j : Fin 24) : Tt 9 j = 0 := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row09]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row9 (B : Mat24) (j : Fin 24) : (Tt * B) 9 j = 0 := by
  simp [Matrix.mul_apply, tt_row9, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row10 (j : Fin 24) : Tt 10 j = (if j = 20 then (-1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row10]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row10 (B : Mat24) (j : Fin 24) : (Tt * B) 10 j = (-1 * B 20 j) := by
  simp [Matrix.mul_apply, tt_row10, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row14 (j : Fin 24) : Tt 14 j = (if j = 16 then (-1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row14]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row14 (B : Mat24) (j : Fin 24) : (Tt * B) 14 j = (-1 * B 16 j) := by
  simp [Matrix.mul_apply, tt_row14, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row15 (j : Fin 24) : Tt 15 j = 0 := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row15]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row15 (B : Mat24) (j : Fin 24) : (Tt * B) 15 j = 0 := by
  simp [Matrix.mul_apply, tt_row15, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row16 (j : Fin 24) : Tt 16 j = (if j = 14 then (-1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row16]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row16 (B : Mat24) (j : Fin 24) : (Tt * B) 16 j = (-1 * B 14 j) := by
  simp [Matrix.mul_apply, tt_row16, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row20 (j : Fin 24) : Tt 20 j = (if j = 10 then (-1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row20]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row20 (B : Mat24) (j : Fin 24) : (Tt * B) 20 j = (-1 * B 10 j) := by
  simp [Matrix.mul_apply, tt_row20, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row6 (j : Fin 24) : Tx 6 j = (if j = 1 then (-1 : ℝ) else 0) + (if j = 5 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row6 (B : Mat24) (j : Fin 24) : (Tx * B) 6 j = (-1 * B 1 j) + (-1 * B 5 j) := by
  simp [Matrix.mul_apply, tx_row6, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row7 (j : Fin 24) : Tx 7 j = (if j = 0 then (1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row7 (B : Mat24) (j : Fin 24) : (Tx * B) 7 j = (1 * B 0 j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp [tx_row7]
  · intro b _ hb; simp [tx_row7, hb]
  · simp

theorem tx_row9 (j : Fin 24) : Tx 9 j = (if j = 14 then (1 : ℝ) else 0) + (if j = 16 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row9 (B : Mat24) (j : Fin 24) : (Tx * B) 9 j = (1 * B 14 j) + (-1 * B 16 j) := by
  simp [Matrix.mul_apply, tx_row9, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row10 (j : Fin 24) : Tx 10 j = (if j = 15 then (1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row10 (B : Mat24) (j : Fin 24) : (Tx * B) 10 j = (1 * B 15 j) := by
  simp [Matrix.mul_apply, tx_row10, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row14 (j : Fin 24) : Tx 14 j = (if j = 9 then (1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row14 (B : Mat24) (j : Fin 24) : (Tx * B) 14 j = (1 * B 9 j) := by
  simp [Matrix.mul_apply, tx_row14, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row15 (j : Fin 24) : Tx 15 j = (if j = 10 then (1 : ℝ) else 0) + (if j = 20 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row15 (B : Mat24) (j : Fin 24) : (Tx * B) 15 j = (1 * B 10 j) + (-1 * B 20 j) := by
  simp [Matrix.mul_apply, tx_row15, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row16 (j : Fin 24) : Tx 16 j = (if j = 9 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row16 (B : Mat24) (j : Fin 24) : (Tx * B) 16 j = (-1 * B 9 j) := by
  simp [Matrix.mul_apply, tx_row16, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row20 (j : Fin 24) : Tx 20 j = (if j = 15 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row20 (B : Mat24) (j : Fin 24) : (Tx * B) 20 j = (-1 * B 15 j) := by
  simp [Matrix.mul_apply, tx_row20, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row21 (j : Fin 24) : Tx 21 j = (if j = 2 then (-1 : ℝ) else 0) + (if j = 4 then (1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row21 (B : Mat24) (j : Fin 24) : (Tx * B) 21 j = (-1 * B 2 j) + (1 * B 4 j) := by
  simp [Matrix.mul_apply, tx_row21, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row22 (j : Fin 24) : Tx 22 j = (if j = 3 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row22 (B : Mat24) (j : Fin 24) : (Tx * B) 22 j = (-1 * B 3 j) := by
  simp [Matrix.mul_apply, tx_row22, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row23 (j : Fin 24) : Tx 23 j = (if j = 0 then (1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row23 (B : Mat24) (j : Fin 24) : (Tx * B) 23 j = (1 * B 0 j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp [tx_row23]
  · intro b _ hb; simp [tx_row23, hb]
  · simp

theorem x_row15 (j : Fin 24) : X 15 j = (if j = 6 then (1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_mul_row15 (B : Mat24) (j : Fin 24) : (X * B) 15 j = (1 * B 6 j) := by
  simp [Matrix.mul_apply, x_row15, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_row16 (j : Fin 24) : X 16 j = (if j = 7 then (1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_mul_row16 (B : Mat24) (j : Fin 24) : (X * B) 16 j = (1 * B 7 j) := by
  simp [Matrix.mul_apply, x_row16, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row6 (j : Fin 24) : Y 6 j = (if j = 12 then (1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.Y_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabYR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row6 (B : Mat24) (j : Fin 24) : (Y * B) 6 j = (1 * B 12 j) := by
  simp [Matrix.mul_apply, y_row6, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row7 (j : Fin 24) : Y 7 j = (if j = 13 then (1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.Y_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabYR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row7 (B : Mat24) (j : Fin 24) : (Y * B) 7 j = (1 * B 13 j) := by
  simp [Matrix.mul_apply, y_row7, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row15 (j : Fin 24) : Y 15 j = (if j = 21 then (-1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.Y_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabYR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row15 (B : Mat24) (j : Fin 24) : (Y * B) 15 j = (-1 * B 21 j) := by
  simp [Matrix.mul_apply, y_row15, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row16 (j : Fin 24) : Y 16 j = (if j = 22 then (-1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.Y_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabYR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row16 (B : Mat24) (j : Fin 24) : (Y * B) 16 j = (-1 * B 22 j) := by
  simp [Matrix.mul_apply, y_row16, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row15 (j : Fin 24) : C4 15 j = (if j = 10 then (2 : ℝ) else 0) + (if j = 15 then (2 : ℝ) else 0) + (if j = 20 then (-2 : ℝ) else 0) := by
  simp only [C4, T, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, l_mul_row2, l_mul_row3, l_mul_row4, l_mul_row12, l_mul_row13, l_mul_row21, l_mul_row22, tt_mul_row6, tt_mul_row7, tt_mul_row9, tt_mul_row10, tt_mul_row14, tt_mul_row15, tt_mul_row16, tt_mul_row20, tx_mul_row6, tx_mul_row7, tx_mul_row9, tx_mul_row10, tx_mul_row14, tx_mul_row15, tx_mul_row16, tx_mul_row20, tx_mul_row21, tx_mul_row22, tx_mul_row23, x_mul_row15, x_mul_row16, y_mul_row6, y_mul_row7, y_mul_row15, y_mul_row16, l_row2, l_row3, l_row4, l_row12, l_row13, l_row21, l_row22, tt_row6, tt_row7, tt_row9, tt_row10, tt_row14, tt_row15, tt_row16, tt_row20, tx_row6, tx_row7, tx_row9, tx_row10, tx_row14, tx_row15, tx_row16, tx_row20, tx_row21, tx_row22, tx_row23, x_row15, x_row16, y_row6, y_row7, y_row15, y_row16]
  split_ifs <;> ring

theorem c4_row16 (j : Fin 24) : C4 16 j = (if j = 9 then (-2 : ℝ) else 0) + (if j = 14 then (-2 : ℝ) else 0) + (if j = 16 then (2 : ℝ) else 0) := by
  simp only [C4, T, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, l_mul_row2, l_mul_row3, l_mul_row4, l_mul_row12, l_mul_row13, l_mul_row21, l_mul_row22, tt_mul_row6, tt_mul_row7, tt_mul_row9, tt_mul_row10, tt_mul_row14, tt_mul_row15, tt_mul_row16, tt_mul_row20, tx_mul_row6, tx_mul_row7, tx_mul_row9, tx_mul_row10, tx_mul_row14, tx_mul_row15, tx_mul_row16, tx_mul_row20, tx_mul_row21, tx_mul_row22, tx_mul_row23, x_mul_row15, x_mul_row16, y_mul_row6, y_mul_row7, y_mul_row15, y_mul_row16, l_row2, l_row3, l_row4, l_row12, l_row13, l_row21, l_row22, tt_row6, tt_row7, tt_row9, tt_row10, tt_row14, tt_row15, tt_row16, tt_row20, tx_row6, tx_row7, tx_row9, tx_row10, tx_row14, tx_row15, tx_row16, tx_row20, tx_row21, tx_row22, tx_row23, x_row15, x_row16, y_row6, y_row7, y_row15, y_row16]
  split_ifs <;> ring

theorem c2_row15 (j : Fin 24) : C2 15 j = (if j = 10 then (8 : ℝ) else 0) + (if j = 20 then (-8 : ℝ) else 0) := by
  simp only [C2, T, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, l_mul_row2, l_mul_row3, l_mul_row4, l_mul_row12, l_mul_row13, l_mul_row21, l_mul_row22, tt_mul_row6, tt_mul_row7, tt_mul_row9, tt_mul_row10, tt_mul_row14, tt_mul_row15, tt_mul_row16, tt_mul_row20, tx_mul_row6, tx_mul_row7, tx_mul_row9, tx_mul_row10, tx_mul_row14, tx_mul_row15, tx_mul_row16, tx_mul_row20, tx_mul_row21, tx_mul_row22, tx_mul_row23, x_mul_row15, x_mul_row16, y_mul_row6, y_mul_row7, y_mul_row15, y_mul_row16, l_row2, l_row3, l_row4, l_row12, l_row13, l_row21, l_row22, tt_row6, tt_row7, tt_row9, tt_row10, tt_row14, tt_row15, tt_row16, tt_row20, tx_row6, tx_row7, tx_row9, tx_row10, tx_row14, tx_row15, tx_row16, tx_row20, tx_row21, tx_row22, tx_row23, x_row15, x_row16, y_row6, y_row7, y_row15, y_row16]
  split_ifs <;> ring

theorem c2_row16 (j : Fin 24) : C2 16 j = (if j = 9 then (-8 : ℝ) else 0) + (if j = 16 then (8 : ℝ) else 0) := by
  simp only [C2, T, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, l_mul_row2, l_mul_row3, l_mul_row4, l_mul_row12, l_mul_row13, l_mul_row21, l_mul_row22, tt_mul_row6, tt_mul_row7, tt_mul_row9, tt_mul_row10, tt_mul_row14, tt_mul_row15, tt_mul_row16, tt_mul_row20, tx_mul_row6, tx_mul_row7, tx_mul_row9, tx_mul_row10, tx_mul_row14, tx_mul_row15, tx_mul_row16, tx_mul_row20, tx_mul_row21, tx_mul_row22, tx_mul_row23, x_mul_row15, x_mul_row16, y_mul_row6, y_mul_row7, y_mul_row15, y_mul_row16, l_row2, l_row3, l_row4, l_row12, l_row13, l_row21, l_row22, tt_row6, tt_row7, tt_row9, tt_row10, tt_row14, tt_row15, tt_row16, tt_row20, tx_row6, tx_row7, tx_row9, tx_row10, tx_row14, tx_row15, tx_row16, tx_row20, tx_row21, tx_row22, tx_row23, x_row15, x_row16, y_row6, y_row7, y_row15, y_row16]
  split_ifs <;> ring

theorem c1_row15 (j : Fin 24) : C1 15 j = (if j = 1 then ((-16 / 3 : ℝ) : ℝ) else 0) + (if j = 5 then ((-16 / 3 : ℝ) : ℝ) else 0) := by
  simp only [C1, T, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, l_mul_row2, l_mul_row3, l_mul_row4, l_mul_row12, l_mul_row13, l_mul_row21, l_mul_row22, tt_mul_row6, tt_mul_row7, tt_mul_row9, tt_mul_row10, tt_mul_row14, tt_mul_row15, tt_mul_row16, tt_mul_row20, tx_mul_row6, tx_mul_row7, tx_mul_row9, tx_mul_row10, tx_mul_row14, tx_mul_row15, tx_mul_row16, tx_mul_row20, tx_mul_row21, tx_mul_row22, tx_mul_row23, x_mul_row15, x_mul_row16, y_mul_row6, y_mul_row7, y_mul_row15, y_mul_row16, l_row2, l_row3, l_row4, l_row12, l_row13, l_row21, l_row22, tt_row6, tt_row7, tt_row9, tt_row10, tt_row14, tt_row15, tt_row16, tt_row20, tx_row6, tx_row7, tx_row9, tx_row10, tx_row14, tx_row15, tx_row16, tx_row20, tx_row21, tx_row22, tx_row23, x_row15, x_row16, y_row6, y_row7, y_row15, y_row16]
  split_ifs <;> ring

theorem c1_row16 (j : Fin 24) : C1 16 j = (if j = 0 then ((16 / 3 : ℝ) : ℝ) else 0) := by
  simp only [C1, T, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, l_mul_row2, l_mul_row3, l_mul_row4, l_mul_row12, l_mul_row13, l_mul_row21, l_mul_row22, tt_mul_row6, tt_mul_row7, tt_mul_row9, tt_mul_row10, tt_mul_row14, tt_mul_row15, tt_mul_row16, tt_mul_row20, tx_mul_row6, tx_mul_row7, tx_mul_row9, tx_mul_row10, tx_mul_row14, tx_mul_row15, tx_mul_row16, tx_mul_row20, tx_mul_row21, tx_mul_row22, tx_mul_row23, x_mul_row15, x_mul_row16, y_mul_row6, y_mul_row7, y_mul_row15, y_mul_row16, l_row2, l_row3, l_row4, l_row12, l_row13, l_row21, l_row22, tt_row6, tt_row7, tt_row9, tt_row10, tt_row14, tt_row15, tt_row16, tt_row20, tx_row6, tx_row7, tx_row9, tx_row10, tx_row14, tx_row15, tx_row16, tx_row20, tx_row21, tx_row22, tx_row23, x_row15, x_row16, y_row6, y_row7, y_row15, y_row16]
  split_ifs <;> ring

theorem c0_row15 (j : Fin 24) : C0 15 j = 0 := by
  simp only [C0, T, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, l_mul_row2, l_mul_row3, l_mul_row4, l_mul_row12, l_mul_row13, l_mul_row21, l_mul_row22, tt_mul_row6, tt_mul_row7, tt_mul_row9, tt_mul_row10, tt_mul_row14, tt_mul_row15, tt_mul_row16, tt_mul_row20, tx_mul_row6, tx_mul_row7, tx_mul_row9, tx_mul_row10, tx_mul_row14, tx_mul_row15, tx_mul_row16, tx_mul_row20, tx_mul_row21, tx_mul_row22, tx_mul_row23, x_mul_row15, x_mul_row16, y_mul_row6, y_mul_row7, y_mul_row15, y_mul_row16, l_row2, l_row3, l_row4, l_row12, l_row13, l_row21, l_row22, tt_row6, tt_row7, tt_row9, tt_row10, tt_row14, tt_row15, tt_row16, tt_row20, tx_row6, tx_row7, tx_row9, tx_row10, tx_row14, tx_row15, tx_row16, tx_row20, tx_row21, tx_row22, tx_row23, x_row15, x_row16, y_row6, y_row7, y_row15, y_row16]
  ring

theorem c0_row16 (j : Fin 24) : C0 16 j = (if j = 16 then (16 : ℝ) else 0) := by
  simp only [C0, T, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, l_mul_row2, l_mul_row3, l_mul_row4, l_mul_row12, l_mul_row13, l_mul_row21, l_mul_row22, tt_mul_row6, tt_mul_row7, tt_mul_row9, tt_mul_row10, tt_mul_row14, tt_mul_row15, tt_mul_row16, tt_mul_row20, tx_mul_row6, tx_mul_row7, tx_mul_row9, tx_mul_row10, tx_mul_row14, tx_mul_row15, tx_mul_row16, tx_mul_row20, tx_mul_row21, tx_mul_row22, tx_mul_row23, x_mul_row15, x_mul_row16, y_mul_row6, y_mul_row7, y_mul_row15, y_mul_row16, l_row2, l_row3, l_row4, l_row12, l_row13, l_row21, l_row22, tt_row6, tt_row7, tt_row9, tt_row10, tt_row14, tt_row15, tt_row16, tt_row20, tx_row6, tx_row7, tx_row9, tx_row10, tx_row14, tx_row15, tx_row16, tx_row20, tx_row21, tx_row22, tx_row23, x_row15, x_row16, y_row6, y_row7, y_row15, y_row16]
  split_ifs <;> ring

open CPhysOutputHermitianSymmetries134 (lift)

theorem j_row5 (k : Fin 8) : KWCPhys363.j 5 k = 0 := by
  fin_cases k
  all_goals first | exact KWCPhysFrame007.j_entry5_0 | exact KWCPhysFrame007.j_entry5_1 |
    exact KWCPhysFrame007.j_entry5_2 | exact KWCPhysFrame007.j_entry5_3 |
    exact KWCPhysFrame007.j_entry5_4 | exact KWCPhysFrame007.j_entry5_5 |
    exact KWCPhysFrame007.j_entry5_6 | exact KWCPhysFrame007.j_entry5_7

theorem slot15 : slot (15 : Fin 24) = 5 := by rfl
theorem slot16 : slot (16 : Fin 24) = 5 := by rfl
theorem slot17 : slot (17 : Fin 24) = 5 := by rfl
theorem l_row15' (j : Fin 24) : L 15 j = 0 := by
  change L ⟨15, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_15]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem l_row16' (j : Fin 24) : L 16 j = if j = 17 then -1 else 0 := by
  change L ⟨16, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_16]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem l_row17' (j : Fin 24) : L 17 j = if j = 16 then 1 else 0 := by
  change L ⟨17, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_17]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem g_row15 (j : Fin 24) : G 15 j = 0 := by
  simp only [G, Matrix.add_apply, kr, slot15, j_row5, zero_mul, l_row15', add_zero]
theorem g_row16 (j : Fin 24) : G 16 j = if j = 17 then -1 else 0 := by
  simp only [G, Matrix.add_apply, kr, slot16, j_row5, zero_mul, l_row16', zero_add]
theorem g_row17 (j : Fin 24) : G 17 j = if j = 16 then 1 else 0 := by
  simp only [G, Matrix.add_apply, kr, slot17, j_row5, zero_mul, l_row17', zero_add]

theorem g_col (r k : Fin 24) : G k r = -G r k := by
  exact congrArg (fun A : Mat24 => A r k) KWCPhysFrame007.G_skew
theorem l_col (r k : Fin 24) : L k r = -L r k := by
  exact congrArg (fun A : Mat24 => A r k) KWCPhysFrame007.L_skew

noncomputable def mode (b : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  ((4 : ℂ) * Complex.I) • 1 + lift (G + b • L)

theorem mode_row15 (b : ℝ) (j : Fin 24) : mode b 15 j =
    if j = 15 then 4 * Complex.I else 0 := by
  fin_cases j <;> norm_num [mode, lift, g_row15, l_row15', Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem mode_row16 (b : ℝ) (j : Fin 24) : mode b 16 j =
    (if j = 16 then 4 * Complex.I else 0) + (if j = 17 then -((1+b : ℝ) : ℂ) else 0) := by
  fin_cases j <;> norm_num [mode, lift, g_row16, l_row16', Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> push_cast <;> ring
theorem mode_row17 (b : ℝ) (j : Fin 24) : mode b 17 j =
    (if j = 17 then 4 * Complex.I else 0) + (if j = 16 then ((1+b : ℝ) : ℂ) else 0) := by
  fin_cases j <;> norm_num [mode, lift, g_row17, l_row17', Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> push_cast <;> ring

theorem mode_col15 (b : ℝ) (j : Fin 24) : mode b j 15 =
    if j = 15 then 4 * Complex.I else 0 := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, g_col 15, l_col 15, g_row15, l_row15', neg_zero, mul_zero, add_zero, Complex.ofReal_zero]
  fin_cases j <;> norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem mode_col16 (b : ℝ) (j : Fin 24) : mode b j 16 =
    (if j = 16 then 4 * Complex.I else 0) + (if j = 17 then ((1+b : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, g_col 16, l_col 16, g_row16, l_row16']
  fin_cases j <;> norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> push_cast <;> ring

theorem gram_row15 (b : ℝ) (j : Fin 24) :
    ((mode b).conjTranspose * mode b) 15 j = if j = 15 then 16 else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_col15, sum24]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  rw [mode_row15]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

theorem real_pow_re (x : ℝ) (n : ℕ) : ((x : ℂ)^n).re = x^n := by
  rw [← Complex.ofReal_pow]
  rfl
theorem real_pow_im (x : ℝ) (n : ℕ) : ((x : ℂ)^n).im = 0 := by
  rw [← Complex.ofReal_pow]
  rfl
theorem gram_row16 (b : ℝ) (j : Fin 24) :
    ((mode b).conjTranspose * mode b) 16 j =
      (if j = 16 then ((16+(1+b)^2 : ℝ) : ℂ) else 0) +
      (if j = 17 then ((8*(1+b) : ℝ) : ℂ) * Complex.I else 0) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_col16, sum24]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  rw [mode_row16, mode_row17]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  all_goals apply Complex.ext <;> norm_num [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring

theorem nwf (h r : ℝ) : ZPN209.litN h r =
    r^4 • C4 + (r^2*h^2) • C2 + (r*h^3) • C1 + h^4 • C0 := by
  exact CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r

noncomputable def residual (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) • ((mode (a h)).conjTranspose * mode (a h) -
    (1/16 : ℂ) • ((mode 0).conjTranspose * mode 0)) +
  (((h^2*(q h)^2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1/(16*h^2)+39/64 : ℝ) : ℂ) • 1

noncomputable def diagonal15 (h : ℝ) : ℝ := 15*(p h)⁻¹ +
  2*(s h)^4*(h^2*(q h)^2)⁻¹ + 1/(16*h^2)+39/64
noncomputable def diagonal16 (h : ℝ) : ℝ :=
  (16+(1+a h)^2-17/16)*(p h)⁻¹ +
  (2*(s h)^4+8*(s h)^2*h^2+16*h^4)*(h^2*(q h)^2)⁻¹ + 1/(16*h^2)+39/64
noncomputable def beta (h : ℝ) : ℝ :=
  (2*(s h)^4+8*(s h)^2*h^2)*(h^2*(q h)^2)⁻¹
noncomputable def eta (h : ℝ) : ℝ :=
  (16/3*(s h)*h^3)*(h^2*(q h)^2)⁻¹
noncomputable def delta (h : ℝ) : ℝ := 2*(s h)^4*(h^2*(q h)^2)⁻¹
noncomputable def imag16 (h : ℝ) : ℝ := (15/2+8*a h)*(p h)⁻¹

noncomputable def realification (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun r c => Fin.addCases
    (fun a => Fin.addCases (fun b => (residual h a b).re) (fun b => -(residual h a b).im) c)
    (fun a => Fin.addCases (fun b => (residual h a b).im) (fun b => (residual h a b).re) c) r

noncomputable def scale (z : ℝ) : ℝ := 64*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2
noncomputable def alpha15 (z : ℝ) : ℝ :=
  960*z^2*(3+10*z^2+3*z^4)^2*(1+z^2)^2 + 288*(1-z^2)^6*(1+z^2)^2 +
  (1-z^2)^2*(3+10*z^2+3*z^4)^2*(1+z^2)^2 + 39*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2
noncomputable def alpha16 (z : ℝ) : ℝ :=
  956*z^2*(3+10*z^2+3*z^4)^2*(1+z^2)^2 +
  64*z^2*((3+10*z^2+3*z^4)-6*(1-z^2)^2)^2*(1+z^2)^2 +
  288*(1-z^2)^6*(1+z^2)^2 + 4608*z^2*(1-z^2)^4*(1+z^2)^2 +
  36864*z^4*(1-z^2)^2*(1+z^2)^2 +
  (1-z^2)^2*(3+10*z^2+3*z^4)^2*(1+z^2)^2 + 39*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2
noncomputable def betaP (z : ℝ) : ℝ :=
  288*(1-z^2)^6*(1+z^2)^2 + 4608*z^2*(1-z^2)^4*(1+z^2)^2
noncomputable def etaP (z : ℝ) : ℝ := 6144*z^3*(1-z^2)^3*(1+z^2)^2
noncomputable def deltaP (z : ℝ) : ℝ := 288*(1-z^2)^6*(1+z^2)^2
noncomputable def imagP (z : ℝ) : ℝ :=
  480*z^2*(3+10*z^2+3*z^4)^2*(1+z^2)^2 -
  3072*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)*(1+z^2)^2

theorem residual_15_0 (h : ℝ) : residual h (15 : Fin 24) (0 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_1 (h : ℝ) : residual h (15 : Fin 24) (1 : Fin 24) = ((-eta h) : ℂ) := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_2 (h : ℝ) : residual h (15 : Fin 24) (2 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_3 (h : ℝ) : residual h (15 : Fin 24) (3 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_4 (h : ℝ) : residual h (15 : Fin 24) (4 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_5 (h : ℝ) : residual h (15 : Fin 24) (5 : Fin 24) = ((-eta h) : ℂ) := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_6 (h : ℝ) : residual h (15 : Fin 24) (6 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_7 (h : ℝ) : residual h (15 : Fin 24) (7 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_8 (h : ℝ) : residual h (15 : Fin 24) (8 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_9 (h : ℝ) : residual h (15 : Fin 24) (9 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_10 (h : ℝ) : residual h (15 : Fin 24) (10 : Fin 24) = ((beta h) : ℂ) := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_11 (h : ℝ) : residual h (15 : Fin 24) (11 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_12 (h : ℝ) : residual h (15 : Fin 24) (12 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_13 (h : ℝ) : residual h (15 : Fin 24) (13 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_14 (h : ℝ) : residual h (15 : Fin 24) (14 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_15 (h : ℝ) : residual h (15 : Fin 24) (15 : Fin 24) = ((diagonal15 h) : ℂ) := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_16 (h : ℝ) : residual h (15 : Fin 24) (16 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_17 (h : ℝ) : residual h (15 : Fin 24) (17 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_18 (h : ℝ) : residual h (15 : Fin 24) (18 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_19 (h : ℝ) : residual h (15 : Fin 24) (19 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_20 (h : ℝ) : residual h (15 : Fin 24) (20 : Fin 24) = ((-beta h) : ℂ) := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_21 (h : ℝ) : residual h (15 : Fin 24) (21 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_22 (h : ℝ) : residual h (15 : Fin 24) (22 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_15_23 (h : ℝ) : residual h (15 : Fin 24) (23 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row15, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row15, c2_row15, c1_row15, c0_row15,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_row15 (h : ℝ) (j : Fin 24) : residual h 15 j = if j = 1 then ((-eta h) : ℂ) else if j = 5 then ((-eta h) : ℂ) else if j = 10 then ((beta h) : ℂ) else if j = 15 then ((diagonal15 h) : ℂ) else if j = 20 then ((-beta h) : ℂ) else 0 := by
  fin_cases j <;> simp +decide only [residual_15_0, residual_15_1, residual_15_2, residual_15_3, residual_15_4, residual_15_5, residual_15_6, residual_15_7, residual_15_8, residual_15_9, residual_15_10, residual_15_11, residual_15_12, residual_15_13, residual_15_14, residual_15_15, residual_15_16, residual_15_17, residual_15_18, residual_15_19, residual_15_20, residual_15_21, residual_15_22, residual_15_23, Fin.reduceFinMk, ite_true, ite_false]

theorem residual_16_0 (h : ℝ) : residual h (16 : Fin 24) (0 : Fin 24) = ((eta h) : ℂ) := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_1 (h : ℝ) : residual h (16 : Fin 24) (1 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_2 (h : ℝ) : residual h (16 : Fin 24) (2 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_3 (h : ℝ) : residual h (16 : Fin 24) (3 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_4 (h : ℝ) : residual h (16 : Fin 24) (4 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_5 (h : ℝ) : residual h (16 : Fin 24) (5 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_6 (h : ℝ) : residual h (16 : Fin 24) (6 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_7 (h : ℝ) : residual h (16 : Fin 24) (7 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_8 (h : ℝ) : residual h (16 : Fin 24) (8 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_9 (h : ℝ) : residual h (16 : Fin 24) (9 : Fin 24) = ((-beta h) : ℂ) := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_10 (h : ℝ) : residual h (16 : Fin 24) (10 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_11 (h : ℝ) : residual h (16 : Fin 24) (11 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_12 (h : ℝ) : residual h (16 : Fin 24) (12 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_13 (h : ℝ) : residual h (16 : Fin 24) (13 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_14 (h : ℝ) : residual h (16 : Fin 24) (14 : Fin 24) = ((-delta h) : ℂ) := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_15 (h : ℝ) : residual h (16 : Fin 24) (15 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_16 (h : ℝ) : residual h (16 : Fin 24) (16 : Fin 24) = ((diagonal16 h) : ℂ) := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_17 (h : ℝ) : residual h (16 : Fin 24) (17 : Fin 24) = (imag16 h : ℂ) * Complex.I := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_18 (h : ℝ) : residual h (16 : Fin 24) (18 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_19 (h : ℝ) : residual h (16 : Fin 24) (19 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_20 (h : ℝ) : residual h (16 : Fin 24) (20 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_21 (h : ℝ) : residual h (16 : Fin 24) (21 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_22 (h : ℝ) : residual h (16 : Fin 24) (22 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_16_23 (h : ℝ) : residual h (16 : Fin 24) (23 : Fin 24) = 0 := by
  apply Complex.ext <;>
    simp [residual, gram_row16, lift, nwf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      c4_row16, c2_row16, c1_row16, c0_row16,
      diagonal15, diagonal16, beta, eta, delta, imag16, Matrix.one_apply,
      Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

theorem residual_row16 (h : ℝ) (j : Fin 24) : residual h 16 j = if j = 0 then ((eta h) : ℂ) else if j = 9 then ((-beta h) : ℂ) else if j = 14 then ((-delta h) : ℂ) else if j = 16 then ((diagonal16 h) : ℂ) else if j = 17 then (imag16 h : ℂ) * Complex.I else 0 := by
  fin_cases j <;> simp +decide only [residual_16_0, residual_16_1, residual_16_2, residual_16_3, residual_16_4, residual_16_5, residual_16_6, residual_16_7, residual_16_8, residual_16_9, residual_16_10, residual_16_11, residual_16_12, residual_16_13, residual_16_14, residual_16_15, residual_16_16, residual_16_17, residual_16_18, residual_16_19, residual_16_20, residual_16_21, residual_16_22, residual_16_23, Fin.reduceFinMk, ite_true, ite_false]

theorem castLT15 (hh : (15 : Fin (24+24)).val < 24) :
    (Fin.castLT (15 : Fin (24+24)) hh : Fin 24) = 15 := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]

theorem subNat39 (hh : 24 ≤ (39 : Fin (24+24)).val) :
    Fin.subNat 24 (39 : Fin (24+24)) hh = (15 : Fin 24) := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]

theorem castLT16 (hh : (16 : Fin (24+24)).val < 24) :
    (Fin.castLT (16 : Fin (24+24)) hh : Fin 24) = 16 := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]

theorem subNat40 (hh : 24 ≤ (40 : Fin (24+24)).val) :
    Fin.subNat 24 (40 : Fin (24+24)) hh = (16 : Fin 24) := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]

theorem realification_row15 (h : ℝ) (j : Fin (24+24)) : realification h 15 j = if j = 1 then -eta h else if j = 5 then -eta h else if j = 10 then beta h else if j = 15 then diagonal15 h else if j = 20 then -beta h else 0 := by
  change realification h (15 : Fin (24+24)) j = _
  fin_cases j <;> norm_num [realification, residual_row15, Fin.addCases, castLT15, subNat39, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem q_list15 : ∀ j : Fin (24+24), B557.pget B016.Q016 15 j.val =
    if j = 1 then [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] else if j = 5 then [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] else if j = 10 then [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] else if j = 15 then [297, 0, 7899, 0, 77770, 0, 238485, 0, 334138, 0, 238485, 0, 77770, 0, 7899, 0, 297] else if j = 20 then [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] else if j = 26 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 28 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 35 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 36 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 43 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else [] := by
  decide +kernel

theorem q_poly_15_1 (z : ℝ) : B557.pev [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] z = -etaP z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_poly_15_5 (z : ℝ) : B557.pev [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] z = -etaP z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_poly_15_10 (z : ℝ) : B557.pev [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] z = betaP z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_poly_15_15 (z : ℝ) : B557.pev [297, 0, 7899, 0, 77770, 0, 238485, 0, 334138, 0, 238485, 0, 77770, 0, 7899, 0, 297] z = alpha15 z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_poly_15_20 (z : ℝ) : B557.pev [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] z = -betaP z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_row15 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 15 j.val) z =
    if j = 1 then -etaP z else if j = 5 then -etaP z else if j = 10 then betaP z else if j = 15 then alpha15 z else if j = 20 then -betaP z else 0 := by
  rw [q_list15]
  fin_cases j
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_15_1 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_15_5 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_15_10 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_15_15 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_15_20 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row39 (h : ℝ) (j : Fin (24+24)) : realification h 39 j = if j = 25 then -eta h else if j = 29 then -eta h else if j = 34 then beta h else if j = 39 then diagonal15 h else if j = 44 then -beta h else 0 := by
  change realification h (39 : Fin (24+24)) j = _
  fin_cases j <;> norm_num [realification, residual_row15, Fin.addCases, castLT15, subNat39, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem q_list39 : ∀ j : Fin (24+24), B557.pget B016.Q016 39 j.val =
    if j = 2 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 4 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 11 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 12 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 19 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 25 then [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] else if j = 29 then [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] else if j = 34 then [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] else if j = 39 then [297, 0, 7899, 0, 77770, 0, 238485, 0, 334138, 0, 238485, 0, 77770, 0, 7899, 0, 297] else if j = 44 then [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] else [] := by
  decide +kernel

theorem q_poly_39_25 (z : ℝ) : B557.pev [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] z = -etaP z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_poly_39_29 (z : ℝ) : B557.pev [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] z = -etaP z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_poly_39_34 (z : ℝ) : B557.pev [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] z = betaP z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_poly_39_39 (z : ℝ) : B557.pev [297, 0, 7899, 0, 77770, 0, 238485, 0, 334138, 0, 238485, 0, 77770, 0, 7899, 0, 297] z = alpha15 z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_poly_39_44 (z : ℝ) : B557.pev [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] z = -betaP z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_row39 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 39 j.val) z =
    if j = 25 then -etaP z else if j = 29 then -etaP z else if j = 34 then betaP z else if j = 39 then alpha15 z else if j = 44 then -betaP z else 0 := by
  rw [q_list39]
  fin_cases j
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_39_25 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_39_29 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_39_34 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_39_39 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_39_44 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row16 (h : ℝ) (j : Fin (24+24)) : realification h 16 j = if j = 0 then eta h else if j = 9 then -beta h else if j = 14 then -delta h else if j = 16 then diagonal16 h else if j = 41 then -imag16 h else 0 := by
  change realification h (16 : Fin (24+24)) j = _
  fin_cases j <;> norm_num [realification, residual_row16, Fin.addCases, castLT16, subNat40, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem q_list16 : ∀ j : Fin (24+24), B557.pget B016.Q016 16 j.val =
    if j = 0 then [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] else if j = 9 then [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] else if j = 14 then [-288, 0, 1152, 0, -1152, 0, -1152, 0, 2880, 0, -1152, 0, -1152, 0, 1152, 0, -288] else if j = 16 then [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] else if j = 27 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 37 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 41 then [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] else if j = 42 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else [] := by
  decide +kernel

theorem q_poly_16_0 (z : ℝ) : B557.pev [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] z = etaP z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_poly_16_9 (z : ℝ) : B557.pev [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] z = -betaP z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_poly_16_14 (z : ℝ) : B557.pev [-288, 0, 1152, 0, -1152, 0, -1152, 0, 2880, 0, -1152, 0, -1152, 0, 1152, 0, -288] z = -deltaP z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_poly_16_16 (z : ℝ) : B557.pev [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] z = alpha16 z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_poly_16_41 (z : ℝ) : B557.pev [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] z = -imagP z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_row16 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 16 j.val) z =
    if j = 0 then etaP z else if j = 9 then -betaP z else if j = 14 then -deltaP z else if j = 16 then alpha16 z else if j = 41 then -imagP z else 0 := by
  rw [q_list16]
  fin_cases j
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_16_0 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_16_9 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_16_14 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_16_16 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_16_41 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row40 (h : ℝ) (j : Fin (24+24)) : realification h 40 j = if j = 17 then imag16 h else if j = 24 then eta h else if j = 33 then -beta h else if j = 38 then -delta h else if j = 40 then diagonal16 h else 0 := by
  change realification h (40 : Fin (24+24)) j = _
  fin_cases j <;> norm_num [realification, residual_row16, Fin.addCases, castLT16, subNat40, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem q_list40 : ∀ j : Fin (24+24), B557.pget B016.Q016 40 j.val =
    if j = 3 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 13 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 17 then [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] else if j = 18 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 24 then [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] else if j = 33 then [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] else if j = 38 then [-288, 0, 1152, 0, -1152, 0, -1152, 0, 2880, 0, -1152, 0, -1152, 0, 1152, 0, -288] else if j = 40 then [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] else [] := by
  decide +kernel

theorem q_poly_40_17 (z : ℝ) : B557.pev [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] z = imagP z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_poly_40_24 (z : ℝ) : B557.pev [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] z = etaP z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_poly_40_33 (z : ℝ) : B557.pev [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] z = -betaP z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_poly_40_38 (z : ℝ) : B557.pev [-288, 0, 1152, 0, -1152, 0, -1152, 0, 2880, 0, -1152, 0, -1152, 0, 1152, 0, -288] z = -deltaP z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_poly_40_40 (z : ℝ) : B557.pev [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] z = alpha16 z := by
  simp [B557.pev, alpha15, alpha16, betaP, etaP, deltaP, imagP]
  <;> ring
theorem q_row40 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 40 j.val) z =
    if j = 17 then imagP z else if j = 24 then etaP z else if j = 33 then -betaP z else if j = 38 then -deltaP z else if j = 40 then alpha16 z else 0 := by
  rw [q_list40]
  fin_cases j
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_40_17 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_40_24 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_40_33 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_40_38 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using q_poly_40_40 z
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · norm_num [B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem chart_p (z : ℝ) : p (2*z/(1+z^2)) = (1-z^2)^2/(1+z^2)^2 := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  unfold p
  field_simp
  <;> ring
theorem chart_s (z : ℝ) (hz0 : 0<z) (hz1 : z<1) :
    s (2*z/(1+z^2)) = (1-z^2)/(1+z^2) := by
  have hd : (0 : ℝ) < 1+z^2 := by positivity
  have hb : (0 : ℝ) < 1-z^2 := by nlinarith
  unfold s
  rw [chart_p]
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  field_simp
theorem chart_q (z : ℝ) : q (2*z/(1+z^2)) =
    (3+10*z^2+3*z^4)/(3*(1+z^2)^2) := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  unfold q
  field_simp
  <;> ring

theorem clear_diagonal15 (z : ℝ) (hz0 : 0<z) (hz1 : z<1) :
    scale z * diagonal15 (2*z/(1+z^2)) = alpha15 z := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3+10*z^2+3*z^4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [diagonal15, a, chart_p, chart_s z hz0 hz1, chart_q]
  unfold scale alpha15
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear_diagonal16 (z : ℝ) (hz0 : 0<z) (hz1 : z<1) :
    scale z * diagonal16 (2*z/(1+z^2)) = alpha16 z := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3+10*z^2+3*z^4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [diagonal16, a, chart_p, chart_s z hz0 hz1, chart_q]
  unfold scale alpha16
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear_beta (z : ℝ) (hz0 : 0<z) (hz1 : z<1) :
    scale z * beta (2*z/(1+z^2)) = betaP z := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3+10*z^2+3*z^4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [beta, a, chart_p, chart_s z hz0 hz1, chart_q]
  unfold scale betaP
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear_eta (z : ℝ) (hz0 : 0<z) (hz1 : z<1) :
    scale z * eta (2*z/(1+z^2)) = etaP z := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3+10*z^2+3*z^4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [eta, a, chart_p, chart_s z hz0 hz1, chart_q]
  unfold scale etaP
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear_delta (z : ℝ) (hz0 : 0<z) (hz1 : z<1) :
    scale z * delta (2*z/(1+z^2)) = deltaP z := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3+10*z^2+3*z^4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [delta, a, chart_p, chart_s z hz0 hz1, chart_q]
  unfold scale deltaP
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear_imag16 (z : ℝ) (hz0 : 0<z) (hz1 : z<1) :
    scale z * imag16 (2*z/(1+z^2)) = imagP z := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3+10*z^2+3*z^4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [imag16, a, chart_p, chart_s z hz0 hz1, chart_q]
  unfold scale imagP
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem literal_rows_reduced15 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val = 15 ∨ i.val = 39) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z = scale z * realification (2*z/(1+z^2)) i j := by
  rcases hi with hi | hi
  · have he : i = (15 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 15 j.val) z = _
    rw [q_row15, realification_row15]
    split_ifs <;> simp only [mul_zero, mul_neg, clear_diagonal15 z hz0 hz1, clear_diagonal16 z hz0 hz1, clear_beta z hz0 hz1, clear_eta z hz0 hz1, clear_delta z hz0 hz1, clear_imag16 z hz0 hz1]
  · have he : i = (39 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 39 j.val) z = _
    rw [q_row39, realification_row39]
    split_ifs <;> simp only [mul_zero, mul_neg, clear_diagonal15 z hz0 hz1, clear_diagonal16 z hz0 hz1, clear_beta z hz0 hz1, clear_eta z hz0 hz1, clear_delta z hz0 hz1, clear_imag16 z hz0 hz1]

theorem literal_rows_reduced16 (z : ℝ) (hz0 : 0<z) (hz1 : z<1)
    (i j : Fin (24+24)) (hi : i.val = 16 ∨ i.val = 40) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z = scale z * realification (2*z/(1+z^2)) i j := by
  rcases hi with hi | hi
  · have he : i = (16 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 16 j.val) z = _
    rw [q_row16, realification_row16]
    split_ifs <;> simp only [mul_zero, mul_neg, clear_diagonal15 z hz0 hz1, clear_diagonal16 z hz0 hz1, clear_beta z hz0 hz1, clear_eta z hz0 hz1, clear_delta z hz0 hz1, clear_imag16 z hz0 hz1]
  · have he : i = (40 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 40 j.val) z = _
    rw [q_row40, realification_row40]
    split_ifs <;> simp only [mul_zero, mul_neg, clear_diagonal15 z hz0 hz1, clear_diagonal16 z hz0 hz1, clear_beta z hz0 hz1, clear_eta z hz0 hz1, clear_delta z hz0 hz1, clear_imag16 z hz0 hz1]

theorem literal_tail016_row_15
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 15 ∨ i.val = 39) :
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let F4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let J4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift G;
    let R4 : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) •
        (F4.conjTranspose * F4 -
          (1 / 16 : ℂ) • (J4.conjTranspose * J4)) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) •
        (1 : Matrix (Fin 24) (Fin 24) ℂ);
    let Ar : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases
          (fun b => (R4 a b).re) (fun b => -(R4 a b).im) c)
        (fun a => Fin.addCases
          (fun b => (R4 a b).im) (fun b => (R4 a b).re) c) r;
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      (64 * z ^ 2 * (1 - z ^ 2) ^ 2 *
        (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Ar i j := by
  intro h F4 J4 R4 Ar
  have hR : R4 = residual h := by
    simp only [R4, F4, J4, residual, mode, zero_smul, add_zero]
  have hA : Ar = realification h := by
    exact congrArg ((fun (R : Matrix (Fin 24) (Fin 24) ℂ) =>
      fun (r c : Fin (24+24)) => Fin.addCases
        (fun (a : Fin 24) => Fin.addCases
          (fun (b : Fin 24) => (R a b).re) (fun (b : Fin 24) => -(R a b).im) c)
        (fun (a : Fin 24) => Fin.addCases
          (fun (b : Fin 24) => (R a b).im) (fun (b : Fin 24) => (R a b).re) c) r) :
      Matrix (Fin 24) (Fin 24) ℂ → Matrix (Fin (24+24)) (Fin (24+24)) ℝ) hR
  rw [hA]
  exact literal_rows_reduced15 z hz0 hz1 i j hi


theorem literal_tail016_row_16
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 16 ∨ i.val = 40) :
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let F4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let J4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift G;
    let R4 : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) •
        (F4.conjTranspose * F4 -
          (1 / 16 : ℂ) • (J4.conjTranspose * J4)) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) •
        (1 : Matrix (Fin 24) (Fin 24) ℂ);
    let Ar : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases
          (fun b => (R4 a b).re) (fun b => -(R4 a b).im) c)
        (fun a => Fin.addCases
          (fun b => (R4 a b).im) (fun b => (R4 a b).re) c) r;
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      (64 * z ^ 2 * (1 - z ^ 2) ^ 2 *
        (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Ar i j := by
  intro h F4 J4 R4 Ar
  have hR : R4 = residual h := by
    simp only [R4, F4, J4, residual, mode, zero_smul, add_zero]
  have hA : Ar = realification h := by
    exact congrArg ((fun (R : Matrix (Fin 24) (Fin 24) ℂ) =>
      fun (r c : Fin (24+24)) => Fin.addCases
        (fun (a : Fin 24) => Fin.addCases
          (fun (b : Fin 24) => (R a b).re) (fun (b : Fin 24) => -(R a b).im) c)
        (fun (a : Fin 24) => Fin.addCases
          (fun (b : Fin 24) => (R a b).im) (fun (b : Fin 24) => (R a b).re) c) r) :
      Matrix (Fin 24) (Fin 24) ℂ → Matrix (Fin (24+24)) (Fin (24+24)) ℝ) hR
  rw [hA]
  exact literal_rows_reduced16 z hz0 hz1 i j hi


end CPhysTail016Rows15_16Clearing240
