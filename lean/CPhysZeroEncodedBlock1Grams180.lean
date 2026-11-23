import CPhysZeroEncodedBlock1Columns180
import CPhysZeroEncodedBlock1Numerator180
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroEncodedBlock1Matching180
open CPhysZeroFixedCorrection169Application

theorem numerator_col_4 (t : ℝ) (i : Fin 24) :
  (CPhysZeroCurrentDerivativeClearing168.numerator t * basis) i 4 =
  ![0, 0, 0, 0, 0, 0, 0, 15*t^7 + 35*t^5 - 35*t^3 - 15*t, 0, 0, 0, 0, 0, 0, 3*t^8 + 12*t^6 - 30*t^4 + 12*t^2 + 3, 0, 3*t^8 + 12*t^6 - 30*t^4 + 12*t^2 + 3, 0, 0, 0, 0, 0, 0, -15*t^7 - 35*t^5 + 35*t^3 + 15*t] i := by
  rw [numerator_expansion]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    primitive_0_4, primitive_1_4, primitive_2_4, primitive_3_4, primitive_4_4, primitive_5_4, primitive_6_4, primitive_7_4, primitive_8_4]
  fin_cases i <;> norm_num [Matrix.cons_val] <;> ring

theorem numeratorp_col_4 (t : ℝ) (i : Fin 24) :
  (CPhysZeroCurrentDerivativeClearing168.numeratorp t * basis) i 4 =
  ![0, 0, 0, 0, 0, 0, 0, 105*t^6 + 175*t^4 - 105*t^2 - 15, 0, 0, 0, 0, 0, 0, 24*t^7 + 72*t^5 - 120*t^3 + 24*t, 0, 24*t^7 + 72*t^5 - 120*t^3 + 24*t, 0, 0, 0, 0, 0, 0, -105*t^6 - 175*t^4 + 105*t^2 + 15] i := by
  rw [numeratorp_expansion]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    primitive_0_4, primitive_1_4, primitive_2_4, primitive_3_4, primitive_4_4, primitive_5_4, primitive_6_4, primitive_7_4, primitive_8_4]
  fin_cases i <;> norm_num [Matrix.cons_val] <;> ring

theorem left_basis_4 (M : Mat24) (j : Fin 24) : (basis.transpose*M) 4 j = -M 7 j + M 23 j := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, basis, CPhysZeroCertificateBasis163.colsR, Fin.sum_univ_succ, Matrix.cons_val]

theorem left_X_4 (i : Fin 24) : (basis.transpose*X) 4 i = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, (CPhysZeroCertificateBasis163.OZ.transpose*XZ) 4 i = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast, X_cast]
  rw [show (CPhysZeroCertificateBasis163.OZ.map (Int.cast : ℤ → ℝ)).transpose = (CPhysZeroCertificateBasis163.OZ.transpose).map Int.cast from rfl]
  rw [← CPhysZeroCertificateBasis163.map_mul_cast]
  simp only [Matrix.map_apply, hz i]
  fin_cases i <;> norm_num

theorem G_col_4 (i : Fin 24) : (G*basis) i 4 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, (CPhysZeroCertificateBasis163.G2lit*CPhysZeroCertificateBasis163.OZ) i 4 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast, CPhysZeroCertificateBasis163.G_cast]
  simp only [CPhysZeroCertificateBasis163.G2Z_eq_lit, Matrix.smul_mul]
  rw [← CPhysZeroCertificateBasis163.map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem numerator_col_5 (t : ℝ) (i : Fin 24) :
  (CPhysZeroCurrentDerivativeClearing168.numerator t * basis) i 5 =
  ![0, 0, 0, 0, 0, 0, 0, -3*t^8 - 24*t^6 - 10*t^4 - 24*t^2 - 3, 0, 0, 0, 0, 0, 0, 15*t^7 + 35*t^5 - 35*t^3 - 15*t, 0, 15*t^7 + 35*t^5 - 35*t^3 - 15*t, 0, 0, 0, 0, 0, 0, 3*t^8 + 24*t^6 + 10*t^4 + 24*t^2 + 3] i := by
  rw [numerator_expansion]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    primitive_0_5, primitive_1_5, primitive_2_5, primitive_3_5, primitive_4_5, primitive_5_5, primitive_6_5, primitive_7_5, primitive_8_5]
  fin_cases i <;> norm_num [Matrix.cons_val] <;> ring

theorem numeratorp_col_5 (t : ℝ) (i : Fin 24) :
  (CPhysZeroCurrentDerivativeClearing168.numeratorp t * basis) i 5 =
  ![0, 0, 0, 0, 0, 0, 0, -24*t^7 - 144*t^5 - 40*t^3 - 48*t, 0, 0, 0, 0, 0, 0, 105*t^6 + 175*t^4 - 105*t^2 - 15, 0, 105*t^6 + 175*t^4 - 105*t^2 - 15, 0, 0, 0, 0, 0, 0, 24*t^7 + 144*t^5 + 40*t^3 + 48*t] i := by
  rw [numeratorp_expansion]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    primitive_0_5, primitive_1_5, primitive_2_5, primitive_3_5, primitive_4_5, primitive_5_5, primitive_6_5, primitive_7_5, primitive_8_5]
  fin_cases i <;> norm_num [Matrix.cons_val] <;> ring

theorem left_basis_5 (M : Mat24) (j : Fin 24) : (basis.transpose*M) 5 j = M 14 j + M 16 j := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, basis, CPhysZeroCertificateBasis163.colsR, Fin.sum_univ_succ, Matrix.cons_val]

theorem left_X_5 (i : Fin 24) : (basis.transpose*X) 5 i = ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1] i := by
  have hz : ∀ i : Fin 24, (CPhysZeroCertificateBasis163.OZ.transpose*XZ) 5 i = ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1] i := by decide +kernel
  rw [basis_cast, X_cast]
  rw [show (CPhysZeroCertificateBasis163.OZ.map (Int.cast : ℤ → ℝ)).transpose = (CPhysZeroCertificateBasis163.OZ.transpose).map Int.cast from rfl]
  rw [← CPhysZeroCertificateBasis163.map_mul_cast]
  simp only [Matrix.map_apply, hz i]
  fin_cases i <;> norm_num

theorem G_col_5 (i : Fin 24) : (G*basis) i 5 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, (CPhysZeroCertificateBasis163.G2lit*CPhysZeroCertificateBasis163.OZ) i 5 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast, CPhysZeroCertificateBasis163.G_cast]
  simp only [CPhysZeroCertificateBasis163.G2Z_eq_lit, Matrix.smul_mul]
  rw [← CPhysZeroCertificateBasis163.map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem numerator_col_18 (t : ℝ) (i : Fin 24) :
  (CPhysZeroCurrentDerivativeClearing168.numerator t * basis) i 18 =
  ![0, 0, 0, 0, 0, 0, 0, 0, -15*t^7 - 35*t^5 + 35*t^3 + 15*t, 0, 0, 0, 0, 3*t^8 + 12*t^6 - 30*t^4 + 12*t^2 + 3, 0, 0, 0, -3*t^8 - 12*t^6 + 30*t^4 - 12*t^2 - 3, 0, 0, 0, 0, -15*t^7 - 35*t^5 + 35*t^3 + 15*t, 0] i := by
  rw [numerator_expansion]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    primitive_0_18, primitive_1_18, primitive_2_18, primitive_3_18, primitive_4_18, primitive_5_18, primitive_6_18, primitive_7_18, primitive_8_18]
  fin_cases i <;> norm_num [Matrix.cons_val] <;> ring

theorem numeratorp_col_18 (t : ℝ) (i : Fin 24) :
  (CPhysZeroCurrentDerivativeClearing168.numeratorp t * basis) i 18 =
  ![0, 0, 0, 0, 0, 0, 0, 0, -105*t^6 - 175*t^4 + 105*t^2 + 15, 0, 0, 0, 0, 24*t^7 + 72*t^5 - 120*t^3 + 24*t, 0, 0, 0, -24*t^7 - 72*t^5 + 120*t^3 - 24*t, 0, 0, 0, 0, -105*t^6 - 175*t^4 + 105*t^2 + 15, 0] i := by
  rw [numeratorp_expansion]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    primitive_0_18, primitive_1_18, primitive_2_18, primitive_3_18, primitive_4_18, primitive_5_18, primitive_6_18, primitive_7_18, primitive_8_18]
  fin_cases i <;> norm_num [Matrix.cons_val] <;> ring

theorem left_basis_18 (M : Mat24) (j : Fin 24) : (basis.transpose*M) 18 j = M 8 j + M 22 j := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, basis, CPhysZeroCertificateBasis163.colsR, Fin.sum_univ_succ, Matrix.cons_val]

theorem left_X_18 (i : Fin 24) : (basis.transpose*X) 18 i = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, (CPhysZeroCertificateBasis163.OZ.transpose*XZ) 18 i = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast, X_cast]
  rw [show (CPhysZeroCertificateBasis163.OZ.map (Int.cast : ℤ → ℝ)).transpose = (CPhysZeroCertificateBasis163.OZ.transpose).map Int.cast from rfl]
  rw [← CPhysZeroCertificateBasis163.map_mul_cast]
  simp only [Matrix.map_apply, hz i]
  fin_cases i <;> norm_num

theorem G_col_18 (i : Fin 24) : (G*basis) i 18 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, (CPhysZeroCertificateBasis163.G2lit*CPhysZeroCertificateBasis163.OZ) i 18 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast, CPhysZeroCertificateBasis163.G_cast]
  simp only [CPhysZeroCertificateBasis163.G2Z_eq_lit, Matrix.smul_mul]
  rw [← CPhysZeroCertificateBasis163.map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem numerator_col_19 (t : ℝ) (i : Fin 24) :
  (CPhysZeroCurrentDerivativeClearing168.numerator t * basis) i 19 =
  ![0, 0, 0, 0, 0, 0, 0, 0, -3*t^8 - 24*t^6 - 10*t^4 - 24*t^2 - 3, 0, 0, 0, 0, -15*t^7 - 35*t^5 + 35*t^3 + 15*t, 0, 0, 0, 15*t^7 + 35*t^5 - 35*t^3 - 15*t, 0, 0, 0, 0, -3*t^8 - 24*t^6 - 10*t^4 - 24*t^2 - 3, 0] i := by
  rw [numerator_expansion]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    primitive_0_19, primitive_1_19, primitive_2_19, primitive_3_19, primitive_4_19, primitive_5_19, primitive_6_19, primitive_7_19, primitive_8_19]
  fin_cases i <;> norm_num [Matrix.cons_val] <;> ring

theorem numeratorp_col_19 (t : ℝ) (i : Fin 24) :
  (CPhysZeroCurrentDerivativeClearing168.numeratorp t * basis) i 19 =
  ![0, 0, 0, 0, 0, 0, 0, 0, -24*t^7 - 144*t^5 - 40*t^3 - 48*t, 0, 0, 0, 0, -105*t^6 - 175*t^4 + 105*t^2 + 15, 0, 0, 0, 105*t^6 + 175*t^4 - 105*t^2 - 15, 0, 0, 0, 0, -24*t^7 - 144*t^5 - 40*t^3 - 48*t, 0] i := by
  rw [numeratorp_expansion]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    primitive_0_19, primitive_1_19, primitive_2_19, primitive_3_19, primitive_4_19, primitive_5_19, primitive_6_19, primitive_7_19, primitive_8_19]
  fin_cases i <;> norm_num [Matrix.cons_val] <;> ring

theorem left_basis_19 (M : Mat24) (j : Fin 24) : (basis.transpose*M) 19 j = -M 13 j + M 17 j := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, basis, CPhysZeroCertificateBasis163.colsR, Fin.sum_univ_succ, Matrix.cons_val]

theorem left_X_19 (i : Fin 24) : (basis.transpose*X) 19 i = ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] i := by
  have hz : ∀ i : Fin 24, (CPhysZeroCertificateBasis163.OZ.transpose*XZ) 19 i = ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] i := by decide +kernel
  rw [basis_cast, X_cast]
  rw [show (CPhysZeroCertificateBasis163.OZ.map (Int.cast : ℤ → ℝ)).transpose = (CPhysZeroCertificateBasis163.OZ.transpose).map Int.cast from rfl]
  rw [← CPhysZeroCertificateBasis163.map_mul_cast]
  simp only [Matrix.map_apply, hz i]
  fin_cases i <;> norm_num

theorem G_col_19 (i : Fin 24) : (G*basis) i 19 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0] i := by
  have hz : ∀ i : Fin 24, (CPhysZeroCertificateBasis163.G2lit*CPhysZeroCertificateBasis163.OZ) i 19 = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0] i := by decide +kernel
  rw [basis_cast, CPhysZeroCertificateBasis163.G_cast]
  simp only [CPhysZeroCertificateBasis163.G2Z_eq_lit, Matrix.smul_mul]
  rw [← CPhysZeroCertificateBasis163.map_mul_cast]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hz i]
  fin_cases i <;> norm_num

theorem gram_N_4_4 (t : ℝ) :
  (basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose *
    CPhysZeroCurrentDerivativeClearing168.numerator t) * basis) 4 4 = 18*t^16 + 594*t^14 + 2028*t^12 - 946*t^10 - 3388*t^8 - 946*t^6 + 2028*t^4 + 594*t^2 + 18 := by
  rw [show basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose * CPhysZeroCurrentDerivativeClearing168.numerator t) * basis =
    (CPhysZeroCurrentDerivativeClearing168.numerator t*basis).transpose * (CPhysZeroCurrentDerivativeClearing168.numerator t*basis) by simp only [Matrix.transpose_mul, Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, numerator_col_4, numerator_col_4]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_numerator_4_4 (t : ℝ) :
  (basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numerator t) * basis) 4 4 = 6*t^8 + 24*t^6 - 60*t^4 + 24*t^2 + 6 := by
  rw [show basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numerator t) * basis =
    (basis.transpose*X) * (CPhysZeroCurrentDerivativeClearing168.numerator t*basis) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [left_X_4, numerator_col_4]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_numeratorp_4_4 (t : ℝ) :
  (basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numeratorp t) * basis) 4 4 = 48*t^7 + 144*t^5 - 240*t^3 + 48*t := by
  rw [show basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numeratorp t) * basis =
    (basis.transpose*X) * (CPhysZeroCurrentDerivativeClearing168.numeratorp t*basis) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [left_X_4, numeratorp_col_4]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_G_4_4 : (basis.transpose * (G.transpose*G) * basis) 4 4 = 0 := by
  rw [show basis.transpose * (G.transpose*G) * basis = (G*basis).transpose * (G*basis) by simp only [Matrix.transpose_mul, Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, G_col_4, G_col_4]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]

theorem gram_N_4_5 (t : ℝ) :
  (basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose *
    CPhysZeroCurrentDerivativeClearing168.numerator t) * basis) 4 5 = -360*t^13 - 2040*t^11 - 2320*t^9 + 2320*t^7 + 2040*t^5 + 360*t^3 := by
  rw [show basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose * CPhysZeroCurrentDerivativeClearing168.numerator t) * basis =
    (CPhysZeroCurrentDerivativeClearing168.numerator t*basis).transpose * (CPhysZeroCurrentDerivativeClearing168.numerator t*basis) by simp only [Matrix.transpose_mul, Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, numerator_col_4, numerator_col_5]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_numerator_4_5 (t : ℝ) :
  (basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numerator t) * basis) 4 5 = 30*t^7 + 70*t^5 - 70*t^3 - 30*t := by
  rw [show basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numerator t) * basis =
    (basis.transpose*X) * (CPhysZeroCurrentDerivativeClearing168.numerator t*basis) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [left_X_4, numerator_col_5]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_numeratorp_4_5 (t : ℝ) :
  (basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numeratorp t) * basis) 4 5 = 210*t^6 + 350*t^4 - 210*t^2 - 30 := by
  rw [show basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numeratorp t) * basis =
    (basis.transpose*X) * (CPhysZeroCurrentDerivativeClearing168.numeratorp t*basis) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [left_X_4, numeratorp_col_5]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_G_4_5 : (basis.transpose * (G.transpose*G) * basis) 4 5 = 0 := by
  rw [show basis.transpose * (G.transpose*G) * basis = (G*basis).transpose * (G*basis) by simp only [Matrix.transpose_mul, Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, G_col_4, G_col_5]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]

theorem gram_N_5_4 (t : ℝ) :
  (basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose *
    CPhysZeroCurrentDerivativeClearing168.numerator t) * basis) 5 4 = -360*t^13 - 2040*t^11 - 2320*t^9 + 2320*t^7 + 2040*t^5 + 360*t^3 := by
  rw [show basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose * CPhysZeroCurrentDerivativeClearing168.numerator t) * basis =
    (CPhysZeroCurrentDerivativeClearing168.numerator t*basis).transpose * (CPhysZeroCurrentDerivativeClearing168.numerator t*basis) by simp only [Matrix.transpose_mul, Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, numerator_col_5, numerator_col_4]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_numerator_5_4 (t : ℝ) :
  (basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numerator t) * basis) 5 4 = 30*t^7 + 70*t^5 - 70*t^3 - 30*t := by
  rw [show basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numerator t) * basis =
    (basis.transpose*X) * (CPhysZeroCurrentDerivativeClearing168.numerator t*basis) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [left_X_5, numerator_col_4]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_numeratorp_5_4 (t : ℝ) :
  (basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numeratorp t) * basis) 5 4 = 210*t^6 + 350*t^4 - 210*t^2 - 30 := by
  rw [show basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numeratorp t) * basis =
    (basis.transpose*X) * (CPhysZeroCurrentDerivativeClearing168.numeratorp t*basis) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [left_X_5, numeratorp_col_4]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_G_5_4 : (basis.transpose * (G.transpose*G) * basis) 5 4 = 0 := by
  rw [show basis.transpose * (G.transpose*G) * basis = (G*basis).transpose * (G*basis) by simp only [Matrix.transpose_mul, Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, G_col_5, G_col_4]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]

theorem gram_N_5_5 (t : ℝ) :
  (basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose *
    CPhysZeroCurrentDerivativeClearing168.numerator t) * basis) 5 5 = 18*t^16 + 738*t^14 + 3372*t^12 + 1598*t^10 - 3260*t^8 + 1598*t^6 + 3372*t^4 + 738*t^2 + 18 := by
  rw [show basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose * CPhysZeroCurrentDerivativeClearing168.numerator t) * basis =
    (CPhysZeroCurrentDerivativeClearing168.numerator t*basis).transpose * (CPhysZeroCurrentDerivativeClearing168.numerator t*basis) by simp only [Matrix.transpose_mul, Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, numerator_col_5, numerator_col_5]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_numerator_5_5 (t : ℝ) :
  (basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numerator t) * basis) 5 5 = -6*t^8 - 48*t^6 - 20*t^4 - 48*t^2 - 6 := by
  rw [show basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numerator t) * basis =
    (basis.transpose*X) * (CPhysZeroCurrentDerivativeClearing168.numerator t*basis) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [left_X_5, numerator_col_5]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_numeratorp_5_5 (t : ℝ) :
  (basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numeratorp t) * basis) 5 5 = -48*t^7 - 288*t^5 - 80*t^3 - 96*t := by
  rw [show basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numeratorp t) * basis =
    (basis.transpose*X) * (CPhysZeroCurrentDerivativeClearing168.numeratorp t*basis) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [left_X_5, numeratorp_col_5]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_G_5_5 : (basis.transpose * (G.transpose*G) * basis) 5 5 = 2 := by
  rw [show basis.transpose * (G.transpose*G) * basis = (G*basis).transpose * (G*basis) by simp only [Matrix.transpose_mul, Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, G_col_5, G_col_5]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]

theorem gram_N_18_18 (t : ℝ) :
  (basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose *
    CPhysZeroCurrentDerivativeClearing168.numerator t) * basis) 18 18 = 18*t^16 + 594*t^14 + 2028*t^12 - 946*t^10 - 3388*t^8 - 946*t^6 + 2028*t^4 + 594*t^2 + 18 := by
  rw [show basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose * CPhysZeroCurrentDerivativeClearing168.numerator t) * basis =
    (CPhysZeroCurrentDerivativeClearing168.numerator t*basis).transpose * (CPhysZeroCurrentDerivativeClearing168.numerator t*basis) by simp only [Matrix.transpose_mul, Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, numerator_col_18, numerator_col_18]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_numerator_18_18 (t : ℝ) :
  (basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numerator t) * basis) 18 18 = 6*t^8 + 24*t^6 - 60*t^4 + 24*t^2 + 6 := by
  rw [show basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numerator t) * basis =
    (basis.transpose*X) * (CPhysZeroCurrentDerivativeClearing168.numerator t*basis) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [left_X_18, numerator_col_18]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_numeratorp_18_18 (t : ℝ) :
  (basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numeratorp t) * basis) 18 18 = 48*t^7 + 144*t^5 - 240*t^3 + 48*t := by
  rw [show basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numeratorp t) * basis =
    (basis.transpose*X) * (CPhysZeroCurrentDerivativeClearing168.numeratorp t*basis) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [left_X_18, numeratorp_col_18]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_G_18_18 : (basis.transpose * (G.transpose*G) * basis) 18 18 = 0 := by
  rw [show basis.transpose * (G.transpose*G) * basis = (G*basis).transpose * (G*basis) by simp only [Matrix.transpose_mul, Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, G_col_18, G_col_18]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]

theorem gram_N_18_19 (t : ℝ) :
  (basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose *
    CPhysZeroCurrentDerivativeClearing168.numerator t) * basis) 18 19 = 360*t^13 + 2040*t^11 + 2320*t^9 - 2320*t^7 - 2040*t^5 - 360*t^3 := by
  rw [show basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose * CPhysZeroCurrentDerivativeClearing168.numerator t) * basis =
    (CPhysZeroCurrentDerivativeClearing168.numerator t*basis).transpose * (CPhysZeroCurrentDerivativeClearing168.numerator t*basis) by simp only [Matrix.transpose_mul, Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, numerator_col_18, numerator_col_19]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_numerator_18_19 (t : ℝ) :
  (basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numerator t) * basis) 18 19 = -30*t^7 - 70*t^5 + 70*t^3 + 30*t := by
  rw [show basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numerator t) * basis =
    (basis.transpose*X) * (CPhysZeroCurrentDerivativeClearing168.numerator t*basis) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [left_X_18, numerator_col_19]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_numeratorp_18_19 (t : ℝ) :
  (basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numeratorp t) * basis) 18 19 = -210*t^6 - 350*t^4 + 210*t^2 + 30 := by
  rw [show basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numeratorp t) * basis =
    (basis.transpose*X) * (CPhysZeroCurrentDerivativeClearing168.numeratorp t*basis) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [left_X_18, numeratorp_col_19]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_G_18_19 : (basis.transpose * (G.transpose*G) * basis) 18 19 = 0 := by
  rw [show basis.transpose * (G.transpose*G) * basis = (G*basis).transpose * (G*basis) by simp only [Matrix.transpose_mul, Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, G_col_18, G_col_19]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]

theorem gram_N_19_18 (t : ℝ) :
  (basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose *
    CPhysZeroCurrentDerivativeClearing168.numerator t) * basis) 19 18 = 360*t^13 + 2040*t^11 + 2320*t^9 - 2320*t^7 - 2040*t^5 - 360*t^3 := by
  rw [show basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose * CPhysZeroCurrentDerivativeClearing168.numerator t) * basis =
    (CPhysZeroCurrentDerivativeClearing168.numerator t*basis).transpose * (CPhysZeroCurrentDerivativeClearing168.numerator t*basis) by simp only [Matrix.transpose_mul, Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, numerator_col_19, numerator_col_18]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_numerator_19_18 (t : ℝ) :
  (basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numerator t) * basis) 19 18 = -30*t^7 - 70*t^5 + 70*t^3 + 30*t := by
  rw [show basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numerator t) * basis =
    (basis.transpose*X) * (CPhysZeroCurrentDerivativeClearing168.numerator t*basis) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [left_X_19, numerator_col_18]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_numeratorp_19_18 (t : ℝ) :
  (basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numeratorp t) * basis) 19 18 = -210*t^6 - 350*t^4 + 210*t^2 + 30 := by
  rw [show basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numeratorp t) * basis =
    (basis.transpose*X) * (CPhysZeroCurrentDerivativeClearing168.numeratorp t*basis) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [left_X_19, numeratorp_col_18]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_G_19_18 : (basis.transpose * (G.transpose*G) * basis) 19 18 = 0 := by
  rw [show basis.transpose * (G.transpose*G) * basis = (G*basis).transpose * (G*basis) by simp only [Matrix.transpose_mul, Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, G_col_19, G_col_18]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]

theorem gram_N_19_19 (t : ℝ) :
  (basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose *
    CPhysZeroCurrentDerivativeClearing168.numerator t) * basis) 19 19 = 18*t^16 + 738*t^14 + 3372*t^12 + 1598*t^10 - 3260*t^8 + 1598*t^6 + 3372*t^4 + 738*t^2 + 18 := by
  rw [show basis.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose * CPhysZeroCurrentDerivativeClearing168.numerator t) * basis =
    (CPhysZeroCurrentDerivativeClearing168.numerator t*basis).transpose * (CPhysZeroCurrentDerivativeClearing168.numerator t*basis) by simp only [Matrix.transpose_mul, Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, numerator_col_19, numerator_col_19]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_numerator_19_19 (t : ℝ) :
  (basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numerator t) * basis) 19 19 = -6*t^8 - 48*t^6 - 20*t^4 - 48*t^2 - 6 := by
  rw [show basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numerator t) * basis =
    (basis.transpose*X) * (CPhysZeroCurrentDerivativeClearing168.numerator t*basis) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [left_X_19, numerator_col_19]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_numeratorp_19_19 (t : ℝ) :
  (basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numeratorp t) * basis) 19 19 = -48*t^7 - 288*t^5 - 80*t^3 - 96*t := by
  rw [show basis.transpose * (X*CPhysZeroCurrentDerivativeClearing168.numeratorp t) * basis =
    (basis.transpose*X) * (CPhysZeroCurrentDerivativeClearing168.numeratorp t*basis) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [left_X_19, numeratorp_col_19]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
  <;> ring

theorem gram_G_19_19 : (basis.transpose * (G.transpose*G) * basis) 19 19 = 2 := by
  rw [show basis.transpose * (G.transpose*G) * basis = (G*basis).transpose * (G*basis) by simp only [Matrix.transpose_mul, Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, G_col_19, G_col_19]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val]
end CPhysZeroEncodedBlock1Matching180
