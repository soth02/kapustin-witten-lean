import D11Port657Data
open KWCPhys363
open scoped Matrix BigOperators
set_option autoImplicit false
namespace CPhysUnit557DenseRows11Polynomial657
open CPhysOutputHermitianSymmetries134 CPhysUnit557Rows10_11Clearing272

theorem lift_G : lift G = Gc := rfl

theorem complex_angular :
    Complex.I • ((1 - Complex.I • Gc) * lift L) =
      lift (G * L) + Complex.I • lift L := by
  rw [Matrix.sub_mul, one_mul, Matrix.smul_mul, ← lift_G, ← lift_mul]
  simp only [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
  abel

theorem rho_lift_rr (M : Mat24) (r c : Fin 24) :
    rho (lift M) (Fin.castAdd 24 r) (Fin.castAdd 24 c) = M r c := by
  simp only [rho, Fin.addCases_left]
  rfl
theorem rho_lift_ri (M : Mat24) (r c : Fin 24) :
    rho (lift M) (Fin.castAdd 24 r) (Fin.natAdd 24 c) = 0 := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right]
  change -(0 : ℝ) = 0
  exact neg_zero
theorem rho_lift_ir (M : Mat24) (r c : Fin 24) :
    rho (lift M) (Fin.natAdd 24 r) (Fin.castAdd 24 c) = 0 := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right]
  rfl
theorem rho_lift_ii (M : Mat24) (r c : Fin 24) :
    rho (lift M) (Fin.natAdd 24 r) (Fin.natAdd 24 c) = M r c := by
  simp only [rho, Fin.addCases_right]
  rfl

theorem rho_angular_rr (r c : Fin 24) :
    rho (Complex.I • ((1 - Complex.I • Gc) * lift L))
      (Fin.castAdd 24 r) (Fin.castAdd 24 c) = (G * L) r c := by
  rw [complex_angular]
  simp only [rho, Fin.addCases_left, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  change (((G * L) r c : ℂ) + Complex.I * (L r c : ℂ)).re = _
  simp
theorem rho_angular_ri (r c : Fin 24) :
    rho (Complex.I • ((1 - Complex.I • Gc) * lift L))
      (Fin.castAdd 24 r) (Fin.natAdd 24 c) = -L r c := by
  rw [complex_angular]
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  change -(((G * L) r c : ℂ) + Complex.I * (L r c : ℂ)).im = _
  simp
theorem rho_angular_ir (r c : Fin 24) :
    rho (Complex.I • ((1 - Complex.I • Gc) * lift L))
      (Fin.natAdd 24 r) (Fin.castAdd 24 c) = L r c := by
  rw [complex_angular]
  simp only [rho, Fin.addCases_left, Fin.addCases_right, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  change (((G * L) r c : ℂ) + Complex.I * (L r c : ℂ)).im = _
  simp
theorem rho_angular_ii (r c : Fin 24) :
    rho (Complex.I • ((1 - Complex.I • Gc) * lift L))
      (Fin.natAdd 24 r) (Fin.natAdd 24 c) = (G * L) r c := by
  rw [complex_angular]
  simp only [rho, Fin.addCases_right, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  change (((G * L) r c : ℂ) + Complex.I * (L r c : ℂ)).re = _
  simp
end CPhysUnit557DenseRows11Polynomial657
