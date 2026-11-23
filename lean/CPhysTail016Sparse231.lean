import CPhysLiteralSignedPotentialQuadratic223
import K016Cert
import CPhysRiccatiBlock4Algebra146
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysTail016IsolatedRows231
open CPhysRiccatiBlock4Algebra146 (Tx Tt sum24)

theorem x_row6 (j : Fin 24) : X 6 j = (if j = 15 then (-1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_mul_row6 (B : Mat24) (j : Fin 24) :
    (X * B) 6 j = -B 15 j := by
  simp [Matrix.mul_apply, x_row6, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_row21 (j : Fin 24) : X 21 j = (if j = 12 then (1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_mul_row21 (B : Mat24) (j : Fin 24) :
    (X * B) 21 j = B 12 j := by
  simp [Matrix.mul_apply, x_row21, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row6 (j : Fin 24) : Y 6 j = (if j = 12 then (1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.Y_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabYR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row6 (B : Mat24) (j : Fin 24) :
    (Y * B) 6 j = B 12 j := by
  simp [Matrix.mul_apply, y_row6, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row21 (j : Fin 24) : Y 21 j = (if j = 15 then (1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.Y_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabYR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row21 (B : Mat24) (j : Fin 24) :
    (Y * B) 21 j = B 15 j := by
  simp [Matrix.mul_apply, y_row21, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row15 (j : Fin 24) : Y 15 j = (if j = 21 then (-1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.Y_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabYR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row15 (B : Mat24) (j : Fin 24) :
    (Y * B) 15 j = -B 21 j := by
  simp [Matrix.mul_apply, y_row15, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row12 (j : Fin 24) : Y 12 j = (if j = 6 then (-1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.Y_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabYR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row12 (B : Mat24) (j : Fin 24) :
    (Y * B) 12 j = -B 6 j := by
  simp [Matrix.mul_apply, y_row12, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row6 (j : Fin 24) : Tx 6 j = (if j = 1 then (-1 : ℝ) else 0) + (if j = 5 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row6 (B : Mat24) (j : Fin 24) :
    (Tx * B) 6 j = -B 1 j + -B 5 j := by
  simp [Matrix.mul_apply, tx_row6, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row21 (j : Fin 24) : Tx 21 j = (if j = 2 then (-1 : ℝ) else 0) + (if j = 4 then (1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row21 (B : Mat24) (j : Fin 24) :
    (Tx * B) 21 j = -B 2 j + B 4 j := by
  simp [Matrix.mul_apply, tx_row21, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row12 (j : Fin 24) : Tx 12 j = (if j = 11 then (-1 : ℝ) else 0) + (if j = 19 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row12 (B : Mat24) (j : Fin 24) :
    (Tx * B) 12 j = -B 11 j + -B 19 j := by
  simp [Matrix.mul_apply, tx_row12, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row15 (j : Fin 24) : Tx 15 j = (if j = 10 then (1 : ℝ) else 0) + (if j = 20 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row15 (B : Mat24) (j : Fin 24) :
    (Tx * B) 15 j = B 10 j + -B 20 j := by
  simp [Matrix.mul_apply, tx_row15, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row1 (j : Fin 24) : Tx 1 j = (if j = 6 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row1 (B : Mat24) (j : Fin 24) :
    (Tx * B) 1 j = -B 6 j := by
  simp [Matrix.mul_apply, tx_row1, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row5 (j : Fin 24) : Tx 5 j = (if j = 6 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row5 (B : Mat24) (j : Fin 24) :
    (Tx * B) 5 j = -B 6 j := by
  simp [Matrix.mul_apply, tx_row5, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row2 (j : Fin 24) : Tx 2 j = (if j = 21 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row2 (B : Mat24) (j : Fin 24) :
    (Tx * B) 2 j = -B 21 j := by
  simp [Matrix.mul_apply, tx_row2, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row4 (j : Fin 24) : Tx 4 j = (if j = 21 then (1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row4 (B : Mat24) (j : Fin 24) :
    (Tx * B) 4 j = B 21 j := by
  simp [Matrix.mul_apply, tx_row4, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row6 (j : Fin 24) : Tt 6 j = 0 := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row06]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row6 (B : Mat24) (j : Fin 24) :
    (Tt * B) 6 j = 0 := by
  simp [Matrix.mul_apply, tt_row6, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row21 (j : Fin 24) : Tt 21 j = 0 := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row21]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row21 (B : Mat24) (j : Fin 24) :
    (Tt * B) 21 j = 0 := by
  simp [Matrix.mul_apply, tt_row21, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row12 (j : Fin 24) : Tt 12 j = 0 := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row12]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row12 (B : Mat24) (j : Fin 24) :
    (Tt * B) 12 j = 0 := by
  simp [Matrix.mul_apply, tt_row12, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row15 (j : Fin 24) : Tt 15 j = 0 := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row15]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row15 (B : Mat24) (j : Fin 24) :
    (Tt * B) 15 j = 0 := by
  simp [Matrix.mul_apply, tt_row15, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row1 (j : Fin 24) : Tt 1 j = (if j = 5 then (-1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row01]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row1 (B : Mat24) (j : Fin 24) :
    (Tt * B) 1 j = -B 5 j := by
  simp [Matrix.mul_apply, tt_row1, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row5 (j : Fin 24) : Tt 5 j = (if j = 1 then (-1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row05]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row5 (B : Mat24) (j : Fin 24) :
    (Tt * B) 5 j = -B 1 j := by
  simp [Matrix.mul_apply, tt_row5, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row2 (j : Fin 24) : Tt 2 j = (if j = 4 then (1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row02]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row2 (B : Mat24) (j : Fin 24) :
    (Tt * B) 2 j = B 4 j := by
  simp [Matrix.mul_apply, tt_row2, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row4 (j : Fin 24) : Tt 4 j = (if j = 2 then (1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row04]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row4 (B : Mat24) (j : Fin 24) :
    (Tt * B) 4 j = B 2 j := by
  simp [Matrix.mul_apply, tt_row4, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row6 (j : Fin 24) : L 6 j = 0 := by
  change L ⟨6, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_6]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row6 (B : Mat24) (j : Fin 24) :
    (L * B) 6 j = 0 := by
  simp [Matrix.mul_apply, l_row6, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row21 (j : Fin 24) : L 21 j = 0 := by
  change L ⟨21, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_21]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row21 (B : Mat24) (j : Fin 24) :
    (L * B) 21 j = 0 := by
  simp [Matrix.mul_apply, l_row21, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row12 (j : Fin 24) : L 12 j = 0 := by
  change L ⟨12, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_12]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row12 (B : Mat24) (j : Fin 24) :
    (L * B) 12 j = 0 := by
  simp [Matrix.mul_apply, l_row12, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row15 (j : Fin 24) : L 15 j = 0 := by
  change L ⟨15, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_15]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row15 (B : Mat24) (j : Fin 24) :
    (L * B) 15 j = 0 := by
  simp [Matrix.mul_apply, l_row15, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row11 (j : Fin 24) : L 11 j = (if j = 10 then (1 : ℝ) else 0) := by
  change L ⟨11, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_11]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row11 (B : Mat24) (j : Fin 24) :
    (L * B) 11 j = B 10 j := by
  simp [Matrix.mul_apply, l_row11, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row19 (j : Fin 24) : L 19 j = (if j = 20 then (-1 : ℝ) else 0) := by
  change L ⟨19, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_19]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row19 (B : Mat24) (j : Fin 24) :
    (L * B) 19 j = -B 20 j := by
  simp [Matrix.mul_apply, l_row19, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row10 (j : Fin 24) : L 10 j = (if j = 11 then (-1 : ℝ) else 0) := by
  change L ⟨10, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_10]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row10 (B : Mat24) (j : Fin 24) :
    (L * B) 10 j = -B 11 j := by
  simp [Matrix.mul_apply, l_row10, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row20 (j : Fin 24) : L 20 j = (if j = 19 then (1 : ℝ) else 0) := by
  change L ⟨20, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_20]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row20 (B : Mat24) (j : Fin 24) :
    (L * B) 20 j = B 19 j := by
  simp [Matrix.mul_apply, l_row20, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem n_row6 (h r : ℝ) (j : Fin 24) :
    ZPN209.litN h r 6 j = if j = 6 then 2 * r ^ 4 else 0 := by
  change ((-8*h^2*(r^2+4*h^2/3)) • Tt +
    ((r^2+4*h^2/3)+8*h^2/3) • (r^2 • Tx + (r^2+4*h^2) • Tt) -
    (16*r*h^3/3) • (Y*L) - (16*h^4/3) • (X*Y*L) +
    X * ((2*r*h*(r^2+4*h^2/3)) • (Tx+Tt) -
      (2*r*h) • (r^2 • Tx + (r^2+4*h^2) • Tt)) +
    Y * ((2*r*h*(r^2+4*h^2/3)) • (L*Tx-Tx*L) -
      (2*r*h) • (L*(r^2 • Tx+(r^2+4*h^2) • Tt) -
        (r^2 • Tx+(r^2+4*h^2) • Tt)*L)) +
    (r^2 • Tx+(r^2+4*h^2) • Tt)*(r^2 • Tx+(r^2+4*h^2) • Tt)) 6 j = _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    x_mul_row6, x_mul_row21, y_mul_row6, y_mul_row21, y_mul_row15, y_mul_row12, tx_mul_row6, tx_mul_row21, tx_mul_row12, tx_mul_row15, tx_mul_row1, tx_mul_row5, tx_mul_row2, tx_mul_row4, tt_mul_row6, tt_mul_row21, tt_mul_row12, tt_mul_row15, tt_mul_row1, tt_mul_row5, tt_mul_row2, tt_mul_row4, l_mul_row6, l_mul_row21, l_mul_row12, l_mul_row15, l_mul_row11, l_mul_row19, l_mul_row10, l_mul_row20,
    x_row6, x_row21, y_row6, y_row21, y_row15, y_row12, tx_row6, tx_row21, tx_row12, tx_row15, tx_row1, tx_row5, tx_row2, tx_row4, tt_row6, tt_row21, tt_row12, tt_row15, tt_row1, tt_row5, tt_row2, tt_row4, l_row6, l_row21, l_row12, l_row15, l_row11, l_row19, l_row10, l_row20]
  split_ifs <;> ring

theorem n_row21 (h r : ℝ) (j : Fin 24) :
    ZPN209.litN h r 21 j = if j = 21 then 2 * r ^ 4 else 0 := by
  change ((-8*h^2*(r^2+4*h^2/3)) • Tt +
    ((r^2+4*h^2/3)+8*h^2/3) • (r^2 • Tx + (r^2+4*h^2) • Tt) -
    (16*r*h^3/3) • (Y*L) - (16*h^4/3) • (X*Y*L) +
    X * ((2*r*h*(r^2+4*h^2/3)) • (Tx+Tt) -
      (2*r*h) • (r^2 • Tx + (r^2+4*h^2) • Tt)) +
    Y * ((2*r*h*(r^2+4*h^2/3)) • (L*Tx-Tx*L) -
      (2*r*h) • (L*(r^2 • Tx+(r^2+4*h^2) • Tt) -
        (r^2 • Tx+(r^2+4*h^2) • Tt)*L)) +
    (r^2 • Tx+(r^2+4*h^2) • Tt)*(r^2 • Tx+(r^2+4*h^2) • Tt)) 21 j = _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    x_mul_row6, x_mul_row21, y_mul_row6, y_mul_row21, y_mul_row15, y_mul_row12, tx_mul_row6, tx_mul_row21, tx_mul_row12, tx_mul_row15, tx_mul_row1, tx_mul_row5, tx_mul_row2, tx_mul_row4, tt_mul_row6, tt_mul_row21, tt_mul_row12, tt_mul_row15, tt_mul_row1, tt_mul_row5, tt_mul_row2, tt_mul_row4, l_mul_row6, l_mul_row21, l_mul_row12, l_mul_row15, l_mul_row11, l_mul_row19, l_mul_row10, l_mul_row20,
    x_row6, x_row21, y_row6, y_row21, y_row15, y_row12, tx_row6, tx_row21, tx_row12, tx_row15, tx_row1, tx_row5, tx_row2, tx_row4, tt_row6, tt_row21, tt_row12, tt_row15, tt_row1, tt_row5, tt_row2, tt_row4, l_row6, l_row21, l_row12, l_row15, l_row11, l_row19, l_row10, l_row20]
  split_ifs <;> ring

end CPhysTail016IsolatedRows231
