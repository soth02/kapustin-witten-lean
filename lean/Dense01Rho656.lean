import Dense01G656
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557DenseRows01Polynomial275
theorem ofReal_ite (P : Prop) [Decidable P] (x y : ℝ) :
    ((if P then x else y : ℝ) : ℂ) = if P then (x : ℂ) else (y : ℂ) := by
  split_ifs <;> rfl

theorem lift_apply (M : Matrix (Fin 24) (Fin 24) ℝ) (r c : Fin 24) :
    CPhysOutputHermitianSymmetries134.lift M r c = (M r c : ℂ) := by
  simp only [CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe]

theorem rho_lift_rr (M : Matrix (Fin 24) (Fin 24) ℝ) (r c : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift M) (Fin.castAdd 24 r) (Fin.castAdd 24 c) = M r c := by
  simp only [rho, Fin.addCases_left, lift_apply, Complex.ofReal_re]

theorem rho_lift_ri (M : Matrix (Fin 24) (Fin 24) ℝ) (r c : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift M) (Fin.castAdd 24 r) (Fin.natAdd 24 c) = 0 := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right, lift_apply, Complex.ofReal_im, neg_zero]

theorem rho_lift_ir (M : Matrix (Fin 24) (Fin 24) ℝ) (r c : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift M) (Fin.natAdd 24 r) (Fin.castAdd 24 c) = 0 := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right, lift_apply, Complex.ofReal_im]

theorem rho_lift_ii (M : Matrix (Fin 24) (Fin 24) ℝ) (r c : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift M) (Fin.natAdd 24 r) (Fin.natAdd 24 c) = M r c := by
  simp only [rho, Fin.addCases_right, lift_apply, Complex.ofReal_re]

theorem complex_GL_row (c : Fin 24) :
    (Gc * CPhysOutputHermitianSymmetries134.lift L) 1 c =
      (if c = 1 then (-1 : ℂ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [Gc, lift_apply, g_1,
    ofReal_ite, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    CPhysUnit557Rows00_01Clearing272.Row1.L_row_2]
  split_ifs <;> norm_num

theorem complex_LL_row (c : Fin 24) :
    (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 1 c =
      (if c = 1 then (-1 : ℂ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [lift_apply, CPhysUnit557Rows00_01Clearing272.Row1.L_row_1,
    ofReal_ite, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    CPhysUnit557Rows00_01Clearing272.Row1.L_row_2]
  split_ifs <;> norm_num

theorem complex_mcL_row (c : Fin 24) :
    ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L) 1 c =
      (if c = 2 then (-1 : ℂ) else 0) + (if c = 1 then Complex.I else 0) := by
  rw [sub_mul, one_mul, smul_mul_assoc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    complex_GL_row, lift_apply, CPhysUnit557Rows00_01Clearing272.Row1.L_row_1, ofReal_ite]
  split_ifs <;> norm_num
theorem n_at_1_1 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 1 1 = (2) + (24) * z ^ 2 + (204) * z ^ 4 + (24) * z ^ 6 + (2) * z ^ 8 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [rho_lift_rr]
  rw [numerator_supplier]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, b] <;> ring
theorem gl_at_1_1 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 1 1 = -1 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_1_1 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 1 1 = -1 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_1_5 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 1 5 = ((-512 / 3)) * z ^ 4 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [rho_lift_rr]
  rw [numerator_supplier]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, b] <;> ring
theorem gl_at_1_5 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 1 5 = 0 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_1_5 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 1 5 = 0 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_1_10 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 1 10 = 0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [rho_lift_rr]
  rw [numerator_supplier]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, b] <;> ring
theorem gl_at_1_10 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 1 10 = 0 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_1_10 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 1 10 = 0 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_1_15 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 1 15 = ((-128 / 3)) * z ^ 3 + ((128 / 3)) * z ^ 5 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [rho_lift_rr]
  rw [numerator_supplier]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, b] <;> ring
theorem gl_at_1_15 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 1 15 = 0 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_1_15 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 1 15 = 0 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_1_20 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 1 20 = ((-256 / 3)) * z ^ 3 + ((256 / 3)) * z ^ 5 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [rho_lift_rr]
  rw [numerator_supplier]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, b] <;> ring
theorem gl_at_1_20 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 1 20 = 0 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_1_20 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 1 20 = 0 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_1_26 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 1 26 = 0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
  rw [rho_lift_ri]
theorem gl_at_1_26 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 1 26 = 1 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_1_26 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 1 26 = 0 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_1_28 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 1 28 = 0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
  rw [rho_lift_ri]
theorem gl_at_1_28 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 1 28 = 0 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_1_28 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 1 28 = 0 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_1_35 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 1 35 = 0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
  rw [rho_lift_ri]
theorem gl_at_1_35 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 1 35 = 0 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_1_35 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 1 35 = 0 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_1_36 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 1 36 = 0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
  rw [rho_lift_ri]
theorem gl_at_1_36 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 1 36 = 0 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_1_36 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 1 36 = 0 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_1_43 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 1 43 = 0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
  rw [rho_lift_ri]
theorem gl_at_1_43 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 1 43 = 0 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_1_43 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 1 43 = 0 := by
  change rho _ (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_25_2 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 25 2 = 0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
  rw [rho_lift_ir]
theorem gl_at_25_2 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 25 2 = -1 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_25_2 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 25 2 = 0 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_25_4 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 25 4 = 0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
  rw [rho_lift_ir]
theorem gl_at_25_4 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 25 4 = 0 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_25_4 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 25 4 = 0 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_25_11 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 25 11 = 0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
  rw [rho_lift_ir]
theorem gl_at_25_11 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 25 11 = 0 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_25_11 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 25 11 = 0 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_25_12 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 25 12 = 0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
  rw [rho_lift_ir]
theorem gl_at_25_12 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 25 12 = 0 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_25_12 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 25 12 = 0 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_25_19 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 25 19 = 0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
  rw [rho_lift_ir]
theorem gl_at_25_19 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 25 19 = 0 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_25_19 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 25 19 = 0 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_25_25 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 25 25 = (2) + (24) * z ^ 2 + (204) * z ^ 4 + (24) * z ^ 6 + (2) * z ^ 8 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
  rw [rho_lift_ii]
  rw [numerator_supplier]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, b] <;> ring
theorem gl_at_25_25 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 25 25 = -1 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_25_25 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 25 25 = -1 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_25_29 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 25 29 = ((-512 / 3)) * z ^ 4 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
  rw [rho_lift_ii]
  rw [numerator_supplier]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, b] <;> ring
theorem gl_at_25_29 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 25 29 = 0 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_25_29 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 25 29 = 0 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_25_34 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 25 34 = 0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
  rw [rho_lift_ii]
  rw [numerator_supplier]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, b] <;> ring
theorem gl_at_25_34 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 25 34 = 0 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_25_34 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 25 34 = 0 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_25_39 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 25 39 = ((-128 / 3)) * z ^ 3 + ((128 / 3)) * z ^ 5 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
  rw [rho_lift_ii]
  rw [numerator_supplier]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, b] <;> ring
theorem gl_at_25_39 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 25 39 = 0 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_25_39 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 25 39 = 0 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem n_at_25_44 (z : ℝ) : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 25 44 = ((-256 / 3)) * z ^ 3 + ((256 / 3)) * z ^ 5 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
  rw [rho_lift_ii]
  rw [numerator_supplier]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, b] <;> ring
theorem gl_at_25_44 : rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 25 44 = 0 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem ll_at_25_44 : rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 25 44 = 0 := by
  change rho _ (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.smul_apply, smul_eq_mul, complex_mcL_row, complex_LL_row]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

end CPhysUnit557DenseRows01Polynomial275
