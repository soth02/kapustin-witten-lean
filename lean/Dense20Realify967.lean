import Dense20Data967
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace Dense20967
open CPhysOutputHermitianSymmetries134 (lift)
open CPhysUnit557Rows20_21Clearing272

theorem rho_lift_rr (A : Mat24) (r c : Fin 24) :
    rho (lift A) (Fin.castAdd 24 r) (Fin.castAdd 24 c) = A r c := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right]
  simp [apply_ite, lift]
theorem rho_lift_ri (A : Mat24) (r c : Fin 24) :
    rho (lift A) (Fin.castAdd 24 r) (Fin.natAdd 24 c) = 0 := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right]
  simp [apply_ite, lift]
theorem rho_lift_ir (A : Mat24) (r c : Fin 24) :
    rho (lift A) (Fin.natAdd 24 r) (Fin.castAdd 24 c) = 0 := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right]
  simp [apply_ite, lift]
theorem rho_lift_ii (A : Mat24) (r c : Fin 24) :
    rho (lift A) (Fin.natAdd 24 r) (Fin.natAdd 24 c) = A r c := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right]
  simp [apply_ite, lift]

theorem il_rr (r c : Fin 24) :
    rho (Complex.I • ((1-Complex.I • Gc)*lift L))
      (Fin.castAdd 24 r) (Fin.castAdd 24 c) = (G*L) r c := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right]
  simp [apply_ite, Gc, lift, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Complex.mul_re, Complex.mul_im]
theorem il_ri (r c : Fin 24) :
    rho (Complex.I • ((1-Complex.I • Gc)*lift L))
      (Fin.castAdd 24 r) (Fin.natAdd 24 c) = -L r c := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right]
  simp [apply_ite, Gc, lift, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Complex.mul_re, Complex.mul_im]
theorem il_ir (r c : Fin 24) :
    rho (Complex.I • ((1-Complex.I • Gc)*lift L))
      (Fin.natAdd 24 r) (Fin.castAdd 24 c) = L r c := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right]
  simp [apply_ite, Gc, lift, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Complex.mul_re, Complex.mul_im]
theorem il_ii (r c : Fin 24) :
    rho (Complex.I • ((1-Complex.I • Gc)*lift L))
      (Fin.natAdd 24 r) (Fin.natAdd 24 c) = (G*L) r c := by
  simp only [rho, Fin.addCases_left, Fin.addCases_right]
  simp [apply_ite, Gc, lift, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Complex.mul_re, Complex.mul_im]

theorem lift_mul (A B : Mat24) : lift A * lift B = lift (A*B) := by
  ext r c
  simp [lift, Matrix.mul_apply, Complex.ofReal_sum]

end Dense20967
