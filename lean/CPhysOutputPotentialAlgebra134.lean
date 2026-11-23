import CPhysFrame007

set_option autoImplicit false
open scoped Matrix
namespace CPhysOutputPotentialAlgebra134
open KWCPhys363

/-! Finite 8x8 and 3x3 helpers (literal signedMatrix rows; no premises). -/

theorem signedMatrix_mul_apply (r : Fin 8 → Fin 8) (sg : Fin 8 → ℝ) (B : Mat8)
    (i k : Fin 8) : (signedMatrix r sg * B) i k = sg i * B (r i) k := by
  simp [Matrix.mul_apply, signedMatrix, ite_mul]

theorem Kmat0_skew : Kmat0.transpose = -Kmat0 := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Kmat0, signedMatrix, Matrix.transpose_apply]

theorem Kmat1_skew : Kmat1.transpose = -Kmat1 := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Kmat1, signedMatrix, Matrix.transpose_apply]

theorem Kmat2_skew : Kmat2.transpose = -Kmat2 := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Kmat2, signedMatrix, Matrix.transpose_apply]

theorem Nx_Kmat0_anticommute : Nx * Kmat0 + Kmat0 * Nx = 0 := by
  ext i k
  simp only [Matrix.add_apply, Matrix.zero_apply, Nx, Kmat0, signedMatrix_mul_apply]
  fin_cases i <;> fin_cases k <;> simp [signedMatrix]

theorem Nx_Kmat1_anticommute : Nx * Kmat1 + Kmat1 * Nx = 0 := by
  ext i k
  simp only [Matrix.add_apply, Matrix.zero_apply, Nx, Kmat1, signedMatrix_mul_apply]
  fin_cases i <;> fin_cases k <;> simp [signedMatrix]

theorem Nx_Kmat2_anticommute : Nx * Kmat2 + Kmat2 * Nx = 0 := by
  ext i k
  simp only [Matrix.add_apply, Matrix.zero_apply, Nx, Kmat2, signedMatrix_mul_apply]
  fin_cases i <;> fin_cases k <;> simp [signedMatrix]

theorem adXf_skew : adXf.transpose = -adXf := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [adXf, Matrix.transpose_apply, Matrix.cons_val_zero', Matrix.cons_val_succ']

theorem adYf_skew : adYf.transpose = -adYf := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [adYf, Matrix.transpose_apply, Matrix.cons_val_zero', Matrix.cons_val_succ']

/-! Lifts through the accepted kr identities of CPhysFrame007. -/

theorem kr_skew_skew (B : Mat8) (D : Mat3) (hB : B.transpose = -B)
    (hD : D.transpose = -D) : (kr B D).transpose = kr B D := by
  rw [KWCPhysFrame007.kr_transpose, hB, hD, KWCPhysFrame007.kr_neg_left,
    KWCPhysFrame007.kr_neg_right, neg_neg]

theorem kr_add_left (B E : Mat8) (D : Mat3) : kr B D + kr E D = kr (B + E) D := by
  ext i k
  exact (add_mul _ _ _).symm

theorem kr_zero_left (D : Mat3) : kr 0 D = 0 := by
  ext i k
  exact zero_mul _

theorem X_kr_anticommute (B : Mat8) (D : Mat3) (hB : Nx * B + B * Nx = 0) :
    X * kr B D + kr B D * X = 0 := by
  rw [X, KWCPhysFrame007.kr_mul, KWCPhysFrame007.kr_mul, Matrix.one_mul,
    Matrix.mul_one, kr_add_left, hB, kr_zero_left]

theorem V0_transpose (h : ℝ) :
    (V0 h).transpose = V0 h := by
  rw [V0, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_add, kr_skew_skew Kmat0 adXf Kmat0_skew adXf_skew,
    kr_skew_skew Kmat1 adYf Kmat1_skew adYf_skew,
    kr_skew_skew Kmat2 adT Kmat2_skew KWCPhysFrame007.adT_skew]

theorem X_V0_anticommute (h : ℝ) :
    X * V0 h + V0 h * X = 0 := by
  have h0 := X_kr_anticommute Kmat0 adXf Nx_Kmat0_anticommute
  have h1 := X_kr_anticommute Kmat1 adYf Nx_Kmat1_anticommute
  have h2 := X_kr_anticommute Kmat2 adT Nx_Kmat2_anticommute
  calc X * V0 h + V0 h * X
      = (p h / (h * q h)) • ((X * kr Kmat0 adXf + kr Kmat0 adXf * X) +
          (X * kr Kmat1 adYf + kr Kmat1 adYf * X)) +
        ((1 + 3*h^2) / (h * q h)) • (X * kr Kmat2 adT + kr Kmat2 adT * X) := by
        simp only [V0, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul, smul_add]
        abel
    _ = 0 := by rw [h0, h1, h2]; simp

end CPhysOutputPotentialAlgebra134
