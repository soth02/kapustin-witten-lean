import Dense12Data
set_option autoImplicit false
open KWCPhys363 CPhysUnit557Rows12_13Clearing272Core CPhysUnit557ModeBlockCompression275
open scoped Matrix BigOperators
namespace Dense12
theorem lift_re (A : Mat24) (i j : Fin 24) : (CPhysOutputHermitianSymmetries134.lift A i j).re = A i j := rfl
theorem lift_im (A : Mat24) (i j : Fin 24) : (CPhysOutputHermitianSymmetries134.lift A i j).im = 0 := rfl

theorem IL_complex (j : Fin 24) :
    (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 12 j = 0 := by
  simp [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Gc, G_row_12,
    Matrix.sub_apply, Matrix.one_apply, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, L_row_12]

theorem LL_complex (j : Fin 24) :
    (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 12 j = 0 := by
  simp [Matrix.mul_apply, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, L_row_12]

theorem rho_IL_12 (j : Fin (24 + 24)) : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 12 j = 0 := by
  change rho _ (Fin.castAdd 24 (12 : Fin 24)) j = 0
  induction j using Fin.addCases <;> simp only [rho, Fin.addCases_left, Fin.addCases_right, IL_complex, Complex.zero_re, Complex.zero_im, neg_zero]

theorem rho_LL_12 (j : Fin (24 + 24)) : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 12 j = 0 := by
  change rho _ (Fin.castAdd 24 (12 : Fin 24)) j = 0
  induction j using Fin.addCases <;> simp only [rho, Fin.addCases_left, Fin.addCases_right, LL_complex, Complex.zero_re, Complex.zero_im, neg_zero]

set_option maxHeartbeats 800000 in
theorem rho_N_12 (z : ℝ) (j : Fin (24 + 24)) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 12 j = (if j = 2 then ((128 / 3 : ℝ) * z ^ 3 + (-128 / 3 : ℝ) * z ^ 5) else 0) + (if j = 4 then ((-128 / 3 : ℝ) * z ^ 3 + (128 / 3 : ℝ) * z ^ 5) else 0) + (if j = 11 then ((-2 / 1 : ℝ) * z ^ 0 + (-24 / 1 : ℝ) * z ^ 2 + (52 / 1 : ℝ) * z ^ 4 + (-24 / 1 : ℝ) * z ^ 6 + (-2 / 1 : ℝ) * z ^ 8) else 0) + (if j = 12 then ((2 / 1 : ℝ) * z ^ 0 + (-8 / 1 : ℝ) * z ^ 2 + (12 / 1 : ℝ) * z ^ 4 + (-8 / 1 : ℝ) * z ^ 6 + (2 / 1 : ℝ) * z ^ 8) else 0) + (if j = 19 then ((-2 / 1 : ℝ) * z ^ 0 + (-24 / 1 : ℝ) * z ^ 2 + (52 / 1 : ℝ) * z ^ 4 + (-24 / 1 : ℝ) * z ^ 6 + (-2 / 1 : ℝ) * z ^ 8) else 0) := by
  change rho _ (Fin.castAdd 24 (12 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    simp only [rho, Fin.addCases_left, Fin.addCases_right, lift_re, lift_im]
    fin_cases c <;> norm_num [N_row_12, b, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
  | right c =>
    simp only [rho, Fin.addCases_left, Fin.addCases_right, lift_re, lift_im]
    fin_cases c <;> norm_num [N_row_12, b, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_square_12 (j : Fin (24 + 24)) : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 12 j = (if j = 12 then 1 else 0) := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (12 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    rw [mode_square_rr]
    simp only [Matrix.mul_apply, G_row_12, zero_mul, Finset.sum_const_zero, sub_zero, mul_zero, neg_zero]
    <;> fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    rw [mode_square_ri]
    simp only [Matrix.mul_apply, G_row_12, zero_mul, Finset.sum_const_zero, sub_zero, mul_zero, neg_zero]
    <;> fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem rho_IL_36 (j : Fin (24 + 24)) : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 36 j = 0 := by
  change rho _ (Fin.natAdd 24 (12 : Fin 24)) j = 0
  induction j using Fin.addCases <;> simp only [rho, Fin.addCases_left, Fin.addCases_right, IL_complex, Complex.zero_re, Complex.zero_im, neg_zero]

theorem rho_LL_36 (j : Fin (24 + 24)) : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 36 j = 0 := by
  change rho _ (Fin.natAdd 24 (12 : Fin 24)) j = 0
  induction j using Fin.addCases <;> simp only [rho, Fin.addCases_left, Fin.addCases_right, LL_complex, Complex.zero_re, Complex.zero_im, neg_zero]

set_option maxHeartbeats 800000 in
theorem rho_N_36 (z : ℝ) (j : Fin (24 + 24)) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 36 j = (if j = 26 then ((128 / 3 : ℝ) * z ^ 3 + (-128 / 3 : ℝ) * z ^ 5) else 0) + (if j = 28 then ((-128 / 3 : ℝ) * z ^ 3 + (128 / 3 : ℝ) * z ^ 5) else 0) + (if j = 35 then ((-2 / 1 : ℝ) * z ^ 0 + (-24 / 1 : ℝ) * z ^ 2 + (52 / 1 : ℝ) * z ^ 4 + (-24 / 1 : ℝ) * z ^ 6 + (-2 / 1 : ℝ) * z ^ 8) else 0) + (if j = 36 then ((2 / 1 : ℝ) * z ^ 0 + (-8 / 1 : ℝ) * z ^ 2 + (12 / 1 : ℝ) * z ^ 4 + (-8 / 1 : ℝ) * z ^ 6 + (2 / 1 : ℝ) * z ^ 8) else 0) + (if j = 43 then ((-2 / 1 : ℝ) * z ^ 0 + (-24 / 1 : ℝ) * z ^ 2 + (52 / 1 : ℝ) * z ^ 4 + (-24 / 1 : ℝ) * z ^ 6 + (-2 / 1 : ℝ) * z ^ 8) else 0) := by
  change rho _ (Fin.natAdd 24 (12 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    simp only [rho, Fin.addCases_left, Fin.addCases_right, lift_re, lift_im]
    fin_cases c <;> norm_num [N_row_12, b, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
  | right c =>
    simp only [rho, Fin.addCases_left, Fin.addCases_right, lift_re, lift_im]
    fin_cases c <;> norm_num [N_row_12, b, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_square_36 (j : Fin (24 + 24)) : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 36 j = (if j = 36 then 1 else 0) := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (12 : Fin 24)) j = _
  induction j using Fin.addCases with
  | left c =>
    rw [mode_square_ir]
    simp only [Matrix.mul_apply, G_row_12, zero_mul, Finset.sum_const_zero, sub_zero, mul_zero, neg_zero]
    <;> fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  | right c =>
    rw [mode_square_ii]
    simp only [Matrix.mul_apply, G_row_12, zero_mul, Finset.sum_const_zero, sub_zero, mul_zero, neg_zero]
    <;> fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

end Dense12