import Dense14Data657
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace Dense14Structural657
open CPhysOutputHermitianSymmetries134

theorem complex_iGL :
    Complex.I • ((1 - Complex.I • Gc) * lift L) =
      lift (G * L) + Complex.I • lift L := by
  change Complex.I • ((1 - Complex.I • lift G) * lift L) = _
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, ← lift_mul]
  rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

theorem complex_LL : lift L * lift L = lift (L * L) :=
  (lift_mul L L).symm

theorem rho_rr (A : Matrix (Fin 24) (Fin 24) ℂ) (r c : Fin 24) :
    rho A (Fin.castAdd 24 r) (Fin.castAdd 24 c) = (A r c).re := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right]
theorem rho_ri (A : Matrix (Fin 24) (Fin 24) ℂ) (r c : Fin 24) :
    rho A (Fin.castAdd 24 r) (Fin.natAdd 24 c) = -(A r c).im := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right]
theorem rho_ir (A : Matrix (Fin 24) (Fin 24) ℂ) (r c : Fin 24) :
    rho A (Fin.natAdd 24 r) (Fin.castAdd 24 c) = (A r c).im := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right]
theorem rho_ii (A : Matrix (Fin 24) (Fin 24) ℂ) (r c : Fin 24) :
    rho A (Fin.natAdd 24 r) (Fin.natAdd 24 c) = (A r c).re := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right]

theorem N_real (h r : ℝ) (j : Fin 48) :
    rho (lift (ZPN209.litN h r)) 14 j =
      r ^ 4 * ((if j = 9 then 2 else 0) + (if j = 14 then 2 else 0) +
        (if j = 16 then -2 else 0)) +
      (r ^ 2 * h ^ 2) * ((if j = 9 then 8 else 0) + (if j = 14 then 8 else 0)) +
      (r * h ^ 3) * (if j = 0 then (-16 / 3 : ℝ) else 0) +
      h ^ 4 * (if j = 14 then 16 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j
  · change rho _ (Fin.castAdd 24 (14 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [rho_rr]
    simp only [lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_re,
      CPhysUnit557Rows14_15Core272.N_row_14]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change rho _ (Fin.castAdd 24 (14 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [rho_ri]
    simp only [lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_im]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem N_imag (h r : ℝ) (j : Fin 48) :
    rho (lift (ZPN209.litN h r)) 38 j =
      r ^ 4 * ((if j = 33 then 2 else 0) + (if j = 38 then 2 else 0) +
        (if j = 40 then -2 else 0)) +
      (r ^ 2 * h ^ 2) * ((if j = 33 then 8 else 0) + (if j = 38 then 8 else 0)) +
      (r * h ^ 3) * (if j = 24 then (-16 / 3 : ℝ) else 0) +
      h ^ 4 * (if j = 38 then 16 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j
  · change rho _ (Fin.natAdd 24 (14 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [rho_ir]
    simp only [lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_im]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change rho _ (Fin.natAdd 24 (14 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [rho_ii]
    simp only [lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_re,
      CPhysUnit557Rows14_15Core272.N_row_14]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem iGL_real (j : Fin 48) :
    rho (Complex.I • ((1 - Complex.I • Gc) * lift L)) 14 j =
      (if j = 14 then -1 else 0) + (if j = 37 then -1 else 0) := by
  rw [complex_iGL]
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j
  · change rho _ (Fin.castAdd 24 (14 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [rho_rr]
    change _ = _
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, lift, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero,
      add_zero, mul_zero, zero_sub]
    change CPhysUnit557Rows14_15Core272.GL 14 c = _
    rw [CPhysUnit557Rows14_15Core272.GL_row_14]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change rho _ (Fin.castAdd 24 (14 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [rho_ri]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, lift, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, Complex.add_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
      add_zero, mul_zero, zero_add, CPhysUnit557Rows14_15Core272.L_row_14]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem iGL_imag (j : Fin 48) :
    rho (Complex.I • ((1 - Complex.I • Gc) * lift L)) 38 j =
      (if j = 38 then -1 else 0) + (if j = 13 then 1 else 0) := by
  rw [complex_iGL]
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j
  · change rho _ (Fin.natAdd 24 (14 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [rho_ir]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, lift, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, Complex.add_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
      add_zero, mul_zero, zero_add, CPhysUnit557Rows14_15Core272.L_row_14]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change rho _ (Fin.natAdd 24 (14 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [rho_ii]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, lift, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero,
      add_zero, mul_zero, zero_sub]
    change CPhysUnit557Rows14_15Core272.GL 14 c = _
    rw [CPhysUnit557Rows14_15Core272.GL_row_14]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem LL_real (j : Fin 48) : rho (lift L * lift L) 14 j =
    (if j = 14 then -1 else 0) := by
  rw [complex_LL]
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j
  · change rho _ (Fin.castAdd 24 (14 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [rho_rr]
    simp only [lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_re]
    change CPhysUnit557Rows14_15Core272.LL 14 c = _
    rw [CPhysUnit557Rows14_15Core272.LL_row_14]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change rho _ (Fin.castAdd 24 (14 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [rho_ri]
    simp only [lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_im]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem LL_imag (j : Fin 48) : rho (lift L * lift L) 38 j =
    (if j = 38 then -1 else 0) := by
  rw [complex_LL]
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j
  · change rho _ (Fin.natAdd 24 (14 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [rho_ir]
    simp only [lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_im]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change rho _ (Fin.natAdd 24 (14 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [rho_ii]
    simp only [lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_re]
    change CPhysUnit557Rows14_15Core272.LL 14 c = _
    rw [CPhysUnit557Rows14_15Core272.LL_row_14]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

end Dense14Structural657
