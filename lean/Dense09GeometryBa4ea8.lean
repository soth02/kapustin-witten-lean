import Dense09WeightsBa4ea8
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace Dense09GeometryBa4ea8
open Dense09WeightsBa4ea8
open CPhysUnit557Rows08_09Clearing272

theorem complex_GL_zero (j : Fin 24) :
    (CPhysOutputHermitianSymmetries134.lift G * CPhysOutputHermitianSymmetries134.lift L) 9 j = 0 := by
  have hr := congrArg (fun x : ℝ => Complex.ofRealHom x) (GL_row_9 j)
  simpa only [GL, Matrix.mul_apply, map_sum, map_mul, map_zero, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply] using hr
theorem complex_LL_zero (j : Fin 24) :
    (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 9 j = 0 := by
  simp [CPhysOutputHermitianSymmetries134.lift, Matrix.mul_apply, L_row_9]
theorem complex_McL_zero (j : Fin 24) :
    ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L) 9 j = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  change (CPhysOutputHermitianSymmetries134.lift L) 9 j - Complex.I * (CPhysOutputHermitianSymmetries134.lift G * CPhysOutputHermitianSymmetries134.lift L) 9 j = 0
  rw [complex_GL_zero]
  simp [CPhysOutputHermitianSymmetries134.lift, L_row_9]

theorem lift_G_eq_coe : (fun i j => (G i j : ℂ) : Matrix (Fin 24) (Fin 24) ℂ) = CPhysOutputHermitianSymmetries134.lift G := rfl

theorem N_0 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (1-z^2))) 9 0 = 0 := by
  change ZPN209.litN (2*z) (1-z^2) 9 (0 : Fin 24) = 0
  rw [N_row_9]
  norm_num [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]

theorem LL_0 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 9 0 = 0 := by
  change ((CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 9 (0 : Fin 24)).re = 0
  rw [complex_LL_zero]
  norm_num

theorem McL_0 : rho (Complex.I • ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L)) 9 0 = 0 := by
  change (Complex.I * ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L) 9 (0 : Fin 24)).re = 0
  rw [complex_McL_zero]
  norm_num

theorem N_9 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (1-z^2))) 9 9 = 2 * (1-z^2)^4 := by
  change ZPN209.litN (2*z) (1-z^2) 9 (9 : Fin 24) = 2 * (1-z^2)^4
  rw [N_row_9]
  norm_num [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]
  ring

theorem LL_9 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 9 9 = 0 := by
  change ((CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 9 (9 : Fin 24)).re = 0
  rw [complex_LL_zero]
  norm_num

theorem McL_9 : rho (Complex.I • ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L)) 9 9 = 0 := by
  change (Complex.I * ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L) 9 (9 : Fin 24)).re = 0
  rw [complex_McL_zero]
  norm_num

theorem N_14 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (1-z^2))) 9 14 = 2*(1-z^2)^4 + 32*z^2*(1-z^2)^2 := by
  change ZPN209.litN (2*z) (1-z^2) 9 (14 : Fin 24) = 2*(1-z^2)^4 + 32*z^2*(1-z^2)^2
  rw [N_row_9]
  norm_num [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]
  ring

theorem LL_14 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 9 14 = 0 := by
  change ((CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 9 (14 : Fin 24)).re = 0
  rw [complex_LL_zero]
  norm_num

theorem McL_14 : rho (Complex.I • ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L)) 9 14 = 0 := by
  change (Complex.I * ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L) 9 (14 : Fin 24)).re = 0
  rw [complex_McL_zero]
  norm_num

theorem N_16 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (1-z^2))) 9 16 = -(2*(1-z^2)^4 + 32*z^2*(1-z^2)^2) := by
  change ZPN209.litN (2*z) (1-z^2) 9 (16 : Fin 24) = -(2*(1-z^2)^4 + 32*z^2*(1-z^2)^2)
  rw [N_row_9]
  norm_num [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val8_0, val8_1, val8_2, val8_3, val8_4, val8_5, val8_6, val8_7]
  ring

theorem LL_16 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 9 16 = 0 := by
  change ((CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 9 (16 : Fin 24)).re = 0
  rw [complex_LL_zero]
  norm_num

theorem McL_16 : rho (Complex.I • ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L)) 9 16 = 0 := by
  change (Complex.I * ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L) 9 (16 : Fin 24)).re = 0
  rw [complex_McL_zero]
  norm_num

theorem N_27 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (1-z^2))) 9 27 = 0 := by
  change -(0 : ℝ) = 0
  norm_num

theorem LL_27 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 9 27 = 0 := by
  change -((CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 9 (3 : Fin 24)).im = 0
  rw [complex_LL_zero]
  norm_num

theorem McL_27 : rho (Complex.I • ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L)) 9 27 = 0 := by
  change -(Complex.I * ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L) 9 (3 : Fin 24)).im = 0
  rw [complex_McL_zero]
  norm_num

theorem N_37 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (1-z^2))) 9 37 = 0 := by
  change -(0 : ℝ) = 0
  norm_num

theorem LL_37 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 9 37 = 0 := by
  change -((CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 9 (13 : Fin 24)).im = 0
  rw [complex_LL_zero]
  norm_num

theorem McL_37 : rho (Complex.I • ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L)) 9 37 = 0 := by
  change -(Complex.I * ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L) 9 (13 : Fin 24)).im = 0
  rw [complex_McL_zero]
  norm_num

theorem N_41 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (1-z^2))) 9 41 = 0 := by
  change -(0 : ℝ) = 0
  norm_num

theorem LL_41 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 9 41 = 0 := by
  change -((CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 9 (17 : Fin 24)).im = 0
  rw [complex_LL_zero]
  norm_num

theorem McL_41 : rho (Complex.I • ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L)) 9 41 = 0 := by
  change -(Complex.I * ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L) 9 (17 : Fin 24)).im = 0
  rw [complex_McL_zero]
  norm_num

theorem N_42 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (1-z^2))) 9 42 = 0 := by
  change -(0 : ℝ) = 0
  norm_num

theorem LL_42 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 9 42 = 0 := by
  change -((CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 9 (18 : Fin 24)).im = 0
  rw [complex_LL_zero]
  norm_num

theorem McL_42 : rho (Complex.I • ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L)) 9 42 = 0 := by
  change -(Complex.I * ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L) 9 (18 : Fin 24)).im = 0
  rw [complex_McL_zero]
  norm_num

end Dense09GeometryBa4ea8
