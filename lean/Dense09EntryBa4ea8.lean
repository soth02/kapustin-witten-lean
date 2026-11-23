import Dense09WeightsBa4ea8
import Dense09GeometryBa4ea8
import Dense09ScalarBa4ea8
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace Dense09EntryBa4ea8
open CPhysUnit557Rows08_09Clearing272 Dense09WeightsBa4ea8 Dense09GeometryBa4ea8 Dense09ScalarBa4ea8

theorem lambda_def_eq : CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM = Λ := rfl

theorem physical_polynomial_0 (z : ℝ) : Pclear z 9 0 = scalar_0 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  change _ = scalar_0 z
  rw [lift_G_eq_coe, lambda_def_eq, N_0, LL_0, McL_0, LA_row, AL_row, AA_row]
  rw [A_row_0, A_row_9, A_row_14, A_row_16, A_row_27, A_row_37, A_row_41, A_row_42, B_row_9, mode_square_row_9, lambda_row_0, lambda_row_9, lambda_row_14, lambda_row_16, lambda_row_27, lambda_row_37, lambda_row_41, lambda_row_42]
  simp only [Fin.ext_iff, val48_0, val48_9, val48_14, val48_16, val48_27, val48_37, val48_41, val48_42]
  norm_num only [ite_true, ite_false]
  dsimp only [scalar_0, d]
  ring

theorem literal_entry_0 (z : ℝ) : Q z 9 0 = Pclear z 9 0 :=
  (scalar_identity_0 z).trans (physical_polynomial_0 z).symm

theorem physical_polynomial_9 (z : ℝ) : Pclear z 9 9 = scalar_9 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  change _ = scalar_9 z
  rw [lift_G_eq_coe, lambda_def_eq, N_9, LL_9, McL_9, LA_row, AL_row, AA_row]
  rw [A_row_0, A_row_9, A_row_14, A_row_16, A_row_27, A_row_37, A_row_41, A_row_42, B_row_9, mode_square_row_9, lambda_row_0, lambda_row_9, lambda_row_14, lambda_row_16, lambda_row_27, lambda_row_37, lambda_row_41, lambda_row_42]
  simp only [Fin.ext_iff, val48_0, val48_9, val48_14, val48_16, val48_27, val48_37, val48_41, val48_42]
  norm_num only [ite_true, ite_false]
  dsimp only [scalar_9, d]
  ring

theorem literal_entry_9 (z : ℝ) : Q z 9 9 = Pclear z 9 9 :=
  (scalar_identity_9 z).trans (physical_polynomial_9 z).symm

theorem physical_polynomial_14 (z : ℝ) : Pclear z 9 14 = scalar_14 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  change _ = scalar_14 z
  rw [lift_G_eq_coe, lambda_def_eq, N_14, LL_14, McL_14, LA_row, AL_row, AA_row]
  rw [A_row_0, A_row_9, A_row_14, A_row_16, A_row_27, A_row_37, A_row_41, A_row_42, B_row_9, mode_square_row_9, lambda_row_0, lambda_row_9, lambda_row_14, lambda_row_16, lambda_row_27, lambda_row_37, lambda_row_41, lambda_row_42]
  simp only [Fin.ext_iff, val48_0, val48_9, val48_14, val48_16, val48_27, val48_37, val48_41, val48_42]
  norm_num only [ite_true, ite_false]
  dsimp only [scalar_14, d]
  ring

theorem literal_entry_14 (z : ℝ) : Q z 9 14 = Pclear z 9 14 :=
  (scalar_identity_14 z).trans (physical_polynomial_14 z).symm

theorem physical_polynomial_16 (z : ℝ) : Pclear z 9 16 = scalar_16 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  change _ = scalar_16 z
  rw [lift_G_eq_coe, lambda_def_eq, N_16, LL_16, McL_16, LA_row, AL_row, AA_row]
  rw [A_row_0, A_row_9, A_row_14, A_row_16, A_row_27, A_row_37, A_row_41, A_row_42, B_row_9, mode_square_row_9, lambda_row_0, lambda_row_9, lambda_row_14, lambda_row_16, lambda_row_27, lambda_row_37, lambda_row_41, lambda_row_42]
  simp only [Fin.ext_iff, val48_0, val48_9, val48_14, val48_16, val48_27, val48_37, val48_41, val48_42]
  norm_num only [ite_true, ite_false]
  dsimp only [scalar_16, d]
  ring

theorem literal_entry_16 (z : ℝ) : Q z 9 16 = Pclear z 9 16 :=
  (scalar_identity_16 z).trans (physical_polynomial_16 z).symm

theorem physical_polynomial_27 (z : ℝ) : Pclear z 9 27 = scalar_27 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  change _ = scalar_27 z
  rw [lift_G_eq_coe, lambda_def_eq, N_27, LL_27, McL_27, LA_row, AL_row, AA_row]
  rw [A_row_0, A_row_9, A_row_14, A_row_16, A_row_27, A_row_37, A_row_41, A_row_42, B_row_9, mode_square_row_9, lambda_row_0, lambda_row_9, lambda_row_14, lambda_row_16, lambda_row_27, lambda_row_37, lambda_row_41, lambda_row_42]
  simp only [Fin.ext_iff, val48_0, val48_9, val48_14, val48_16, val48_27, val48_37, val48_41, val48_42]
  norm_num only [ite_true, ite_false]
  dsimp only [scalar_27, d]
  ring

theorem literal_entry_27 (z : ℝ) : Q z 9 27 = Pclear z 9 27 :=
  (scalar_identity_27 z).trans (physical_polynomial_27 z).symm

theorem physical_polynomial_37 (z : ℝ) : Pclear z 9 37 = scalar_37 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  change _ = scalar_37 z
  rw [lift_G_eq_coe, lambda_def_eq, N_37, LL_37, McL_37, LA_row, AL_row, AA_row]
  rw [A_row_0, A_row_9, A_row_14, A_row_16, A_row_27, A_row_37, A_row_41, A_row_42, B_row_9, mode_square_row_9, lambda_row_0, lambda_row_9, lambda_row_14, lambda_row_16, lambda_row_27, lambda_row_37, lambda_row_41, lambda_row_42]
  simp only [Fin.ext_iff, val48_0, val48_9, val48_14, val48_16, val48_27, val48_37, val48_41, val48_42]
  norm_num only [ite_true, ite_false]
  dsimp only [scalar_37, d]
  ring

theorem literal_entry_37 (z : ℝ) : Q z 9 37 = Pclear z 9 37 :=
  (scalar_identity_37 z).trans (physical_polynomial_37 z).symm

theorem physical_polynomial_41 (z : ℝ) : Pclear z 9 41 = scalar_41 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  change _ = scalar_41 z
  rw [lift_G_eq_coe, lambda_def_eq, N_41, LL_41, McL_41, LA_row, AL_row, AA_row]
  rw [A_row_0, A_row_9, A_row_14, A_row_16, A_row_27, A_row_37, A_row_41, A_row_42, B_row_9, mode_square_row_9, lambda_row_0, lambda_row_9, lambda_row_14, lambda_row_16, lambda_row_27, lambda_row_37, lambda_row_41, lambda_row_42]
  simp only [Fin.ext_iff, val48_0, val48_9, val48_14, val48_16, val48_27, val48_37, val48_41, val48_42]
  norm_num only [ite_true, ite_false]
  dsimp only [scalar_41, d]
  ring

theorem literal_entry_41 (z : ℝ) : Q z 9 41 = Pclear z 9 41 :=
  (scalar_identity_41 z).trans (physical_polynomial_41 z).symm

theorem physical_polynomial_42 (z : ℝ) : Pclear z 9 42 = scalar_42 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  change _ = scalar_42 z
  rw [lift_G_eq_coe, lambda_def_eq, N_42, LL_42, McL_42, LA_row, AL_row, AA_row]
  rw [A_row_0, A_row_9, A_row_14, A_row_16, A_row_27, A_row_37, A_row_41, A_row_42, B_row_9, mode_square_row_9, lambda_row_0, lambda_row_9, lambda_row_14, lambda_row_16, lambda_row_27, lambda_row_37, lambda_row_41, lambda_row_42]
  simp only [Fin.ext_iff, val48_0, val48_9, val48_14, val48_16, val48_27, val48_37, val48_41, val48_42]
  norm_num only [ite_true, ite_false]
  dsimp only [scalar_42, d]
  ring

theorem literal_entry_42 (z : ℝ) : Q z 9 42 = Pclear z 9 42 :=
  (scalar_identity_42 z).trans (physical_polynomial_42 z).symm

end Dense09EntryBa4ea8
