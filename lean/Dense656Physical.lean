import Dense656Data
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace MW43Dense18Data656
open CPhysUnit557Rows18_19Clearing272

theorem rho_rr656 (A : Matrix (Fin 24) (Fin 24) ℂ) (r c : Fin 24) :
    rho A (Fin.castAdd 24 r) (Fin.castAdd 24 c) = (A r c).re := by
  simp [rho]

theorem n_diag656 (z : ℝ) :
    rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 18 18 =
      2 * b z ^ 4 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z)))
    (Fin.castAdd 24 18) (Fin.castAdd 24 18) = _
  rw [rho_rr656]
  change ZPN209.litN (2*z) (b z) 18 18 = _
  rw [N_row_18]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem sl_row656 (j : Fin 24) :
    (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 18 j = 0 := by
  simp [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Gc, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply,
    G_row_18, L_row_18, L_row_9, sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite, apply_ite]

theorem ll_row656 (j : Fin 24) :
    (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 18 j = 0 := by
  simp [Matrix.mul_apply, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, L_row_18]

theorem sl_diag656 :
    rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 18 18 = 0 := by
  change rho _ (Fin.castAdd 24 18) (Fin.castAdd 24 18) = _
  rw [rho_rr656, sl_row656]
  rfl

theorem ll_diag656 :
    rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 18 18 = 0 := by
  change rho _ (Fin.castAdd 24 18) (Fin.castAdd 24 18) = _
  rw [rho_rr656, ll_row656]
  rfl

end MW43Dense18Data656
