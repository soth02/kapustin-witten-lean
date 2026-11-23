import Dense285Q42
import Dense14ModeRows
import CPhysUnit557Rows18_19Clearing272Core
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysUnit557DenseRow18Imag336
open CPhysUnit557DenseRows18Polynomial285
open CPhysUnit557Rows18_19Clearing272

-- Every equality below uses the literal real48 order in STATEMENT.lean.
theorem mode42 (j : Fin 48) :
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 42 j =
    (if j = 42 then 2 else 0) + (if j = 9 then -2 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j
  · change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
        (Fin.natAdd 24 (18 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.mode_square_ir]
    simp only [G_row_18]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
        (Fin.natAdd 24 (18 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.mode_square_ii]
    change (if (18 : Fin 24) = c then 1 else 0) - GG 18 c = _
    rw [GG_row_18]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem rho_lift_ir (A : Matrix (Fin 24) (Fin 24) ℝ) (r c : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift A) (Fin.natAdd 24 r) (Fin.castAdd 24 c) = 0 := by
  simp only [rho, Fin.addCases_right, Fin.addCases_left]
  simp [CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply]

theorem rho_lift_ii (A : Matrix (Fin 24) (Fin 24) ℝ) (r c : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift A) (Fin.natAdd 24 r) (Fin.natAdd 24 c) = A r c := by
  simp only [rho, Fin.addCases_right, Fin.addCases_left]
  simp [CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply]

theorem numerator42 (z : ℝ) (j : Fin 48) :
    rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 42 j =
      (b z)^4 * ((if j = 37 then 2 else 0) + (if j = 41 then 2 else 0) +
        (if j = 42 then 2 else 0)) +
      ((b z)^2 * (2*z)^2) * ((if j = 37 then 8 else 0) + (if j = 41 then 8 else 0)) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j
  · change rho _ (Fin.natAdd 24 (18 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [rho_lift_ir]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change rho _ (Fin.natAdd 24 (18 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [rho_lift_ii, N_row_18]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lambdaA42 (z : ℝ) (j : Fin 48) :
    (Λ * A48 z) 42 j = A48 z 42 j - A48 z 9 j := by
  rw [Matrix.mul_apply]
  have h (t : Fin 48) : Λ 42 t =
      (if t = 42 then 1 else 0) + (if t = 9 then -1 else 0) :=
    CPhysUnit557DenseRows14Polynomial279.lam_42 t
  simp only [h, add_mul, ite_mul, zero_mul, one_mul, neg_one_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring
end CPhysUnit557DenseRow18Imag336
