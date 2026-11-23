import CPhysOutputPotentialAlgebra134

set_option autoImplicit false
open scoped Matrix
namespace CPhysOutputYV0Algebra152
open KWCPhys363
open CPhysOutputPotentialAlgebra134

theorem Nw_Kmat0_anticommute :
    Nw * Kmat0 + Kmat0 * Nw = 0 := by
  ext i k
  simp only [Matrix.add_apply, Matrix.zero_apply, Nw, Kmat0, signedMatrix_mul_apply]
  fin_cases i <;> fin_cases k <;> simp [signedMatrix]

theorem Nw_Kmat1_anticommute :
    Nw * Kmat1 + Kmat1 * Nw = 0 := by
  ext i k
  simp only [Matrix.add_apply, Matrix.zero_apply, Nw, Kmat1, signedMatrix_mul_apply]
  fin_cases i <;> fin_cases k <;> simp [signedMatrix]

theorem Nw_Kmat2_anticommute :
    Nw * Kmat2 + Kmat2 * Nw = 0 := by
  ext i k
  simp only [Matrix.add_apply, Matrix.zero_apply, Nw, Kmat2, signedMatrix_mul_apply]
  fin_cases i <;> fin_cases k <;> simp [signedMatrix]

theorem Y_kr_anticommute (B : Mat8) (D : Mat3) (hB : Nw * B + B * Nw = 0) :
    Y * kr B D + kr B D * Y = 0 := by
  rw [Y, KWCPhysFrame007.kr_mul, KWCPhysFrame007.kr_mul, Matrix.one_mul,
    Matrix.mul_one, kr_add_left, hB, kr_zero_left]

theorem Y_V0_anticommute (h : ℝ) :
    Y * V0 h + V0 h * Y = 0 := by
  have h0 := Y_kr_anticommute Kmat0 adXf Nw_Kmat0_anticommute
  have h1 := Y_kr_anticommute Kmat1 adYf Nw_Kmat1_anticommute
  have h2 := Y_kr_anticommute Kmat2 adT Nw_Kmat2_anticommute
  calc Y * V0 h + V0 h * Y
      = (p h / (h * q h)) • ((Y * kr Kmat0 adXf + kr Kmat0 adXf * Y) +
          (Y * kr Kmat1 adYf + kr Kmat1 adYf * Y)) +
        ((1 + 3*h^2) / (h * q h)) • (Y * kr Kmat2 adT + kr Kmat2 adT * Y) := by
        simp only [V0, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul, smul_add]
        abel
    _ = 0 := by rw [h0, h1, h2]; simp
end CPhysOutputYV0Algebra152
