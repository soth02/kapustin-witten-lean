import C602LowerCoefficientData
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace C602LowerCoefficients
open C602RestrictedActions CPhysZeroCurrentDerivativeClearing168
theorem action0_R : CR = AR A0 := by
  rw [CR_cast]
  simp only [← zmap_mul, action0_Z, AR]
theorem action1_R : Y * G * CR = (1/2 : ℝ) • AR A1 := by
  rw [Y_cast, CPhysZeroCertificateBasis163.G_cast, CR_cast]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  simp only [← zmap_mul, action1_Z, AR]
theorem action2_R : Y * L * CR = AR A2 := by
  rw [Y_cast, L_cast, CR_cast]
  simp only [← zmap_mul, action2_Z, AR]
theorem action3_R : X * Y * G * CR = (1/2 : ℝ) • AR A3 := by
  rw [X_cast, Y_cast, CPhysZeroCertificateBasis163.G_cast, CR_cast]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  simp only [← zmap_mul, action3_Z, AR]
theorem action4_R : X * Y * L * CR = AR A4 := by
  rw [X_cast, Y_cast, L_cast, CR_cast]
  simp only [← zmap_mul, action4_Z, AR]
theorem action5_R : Vxy * CR = AR A5 := by
  rw [Vxy_cast, CR_cast]
  simp only [← zmap_mul, action5_Z, AR]
theorem action6_R : VT * CR = AR A6 := by
  rw [VT_cast, CR_cast]
  simp only [← zmap_mul, action6_Z, AR]
theorem action7_R : X * Vxy * CR = AR A7 := by
  rw [X_cast, Vxy_cast, CR_cast]
  simp only [← zmap_mul, action7_Z, AR]
theorem action8_R : X * VT * CR = AR A8 := by
  rw [X_cast, VT_cast, CR_cast]
  simp only [← zmap_mul, action8_Z, AR]
theorem action9_R : G * CR = (1/2 : ℝ) • AR A9 := by
  rw [CPhysZeroCertificateBasis163.G_cast, CR_cast]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  simp only [← zmap_mul, action9_Z, AR]
theorem numerator_columns (t : ℝ) : (2 : ℝ) • (numerator t * CR) = nR t := by
  simp only [numerator, numeratorp, Pf, Ppf, Ff, Fpf, Jf, Jpf, Tf, Tpf, rho, beta, kap, kapp, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
  simp only [← Matrix.mul_assoc, action1_R, action2_R, action3_R, action4_R, action5_R, action6_R, action7_R, action8_R]
  ext i j
  simp only [nR, evalMat, ncComputed, npcComputed, eval_psums, List.map_ofFn, List.sum_ofFn, Function.comp_def, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, action, weights, weightPrimes, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, AR, Matrix.map_apply, B557.pev_psc, B557.pev_cons, B557.pev_nil, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, smul_eq_mul]
  rw [action0_R]
  simp only [AR, Matrix.map_apply]
  ring
theorem numeratorp_columns (t : ℝ) : (2 : ℝ) • (numeratorp t * CR) = npR t := by
  simp only [numerator, numeratorp, Pf, Ppf, Ff, Fpf, Jf, Jpf, Tf, Tpf, rho, beta, kap, kapp, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
  simp only [← Matrix.mul_assoc, action1_R, action2_R, action3_R, action4_R, action5_R, action6_R, action7_R, action8_R]
  ext i j
  simp only [npR, evalMat, ncComputed, npcComputed, eval_psums, List.map_ofFn, List.sum_ofFn, Function.comp_def, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, action, weights, weightPrimes, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, AR, Matrix.map_apply, B557.pev_psc, B557.pev_cons, B557.pev_nil, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, smul_eq_mul]
  rw [action0_R]
  simp only [AR, Matrix.map_apply]
  ring
theorem NC_actual (t : ℝ) : evalMat NC t = (2 : ℝ) • (numerator t * CR) := by
  rw [eval_NC]; exact (numerator_columns t).symm
theorem NPC_actual (t : ℝ) : evalMat NPC t = (2 : ℝ) • (numeratorp t * CR) := by
  rw [eval_NPC]; exact (numeratorp_columns t).symm
theorem XC_actual (t : ℝ) : evalMat XC t = X * ((2 : ℝ) • (numerator t * CR)) := by
  rw [eval_XC, eval_pmm, eval_pc, ← X_cast, NC_actual]
theorem XPC_actual (t : ℝ) : evalMat XPC t = X * ((2 : ℝ) • (numeratorp t * CR)) := by
  rw [eval_XPC, eval_pmm, eval_pc, ← X_cast, NPC_actual]
end C602LowerCoefficients
