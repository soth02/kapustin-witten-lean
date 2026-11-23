import Row42Core
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysUnit557DenseRow18Imag336
open CPhysUnit557DenseRows18Polynomial285
open CPhysUnit557Rows18_19Clearing272

theorem current18 (c : Fin 24) :
    (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 18 c = 0 := by
  have hGc : Gc = CPhysOutputHermitianSymmetries134.lift G := rfl
  rw [hGc, sub_mul, one_mul, smul_mul_assoc,
    ← CPhysOutputHermitianSymmetries134.lift_mul]
  change Complex.I * ((L 18 c : ℂ) - Complex.I * (GL 18 c : ℂ)) = 0
  rw [L_row_18, GL_row_18]
  simp

theorem current42 (j : Fin 48) :
    rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 42 j = 0 := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j
  · change rho _ (Fin.natAdd 24 (18 : Fin 24)) (Fin.castAdd 24 c) = _
    simp only [rho, Fin.addCases_right, Fin.addCases_left, current18, Complex.zero_im]
  · change rho _ (Fin.natAdd 24 (18 : Fin 24)) (Fin.natAdd 24 c) = _
    simp only [rho, Fin.addCases_right, current18, Complex.zero_re]

theorem ll42 (j : Fin 48) :
    rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 42 j = 0 := by
  rw [← CPhysOutputHermitianSymmetries134.lift_mul]
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j
  · change rho _ (Fin.natAdd 24 (18 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [rho_lift_ir]
  · change rho _ (Fin.natAdd 24 (18 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [rho_lift_ii]
    exact LL_row_18 c

end CPhysUnit557DenseRow18Imag336
