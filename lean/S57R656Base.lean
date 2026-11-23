import S57R656Core
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace S57R656
theorem lr0 (j : Fin 24) : L 0 j = 0 := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply,
    Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem gr0 (j : Fin 24) : G 0 j = 0 := by
  change KWCPhys363.j 0 (slot j) * _ + L 0 j = 0
  rw [CPhysUnitLambda145.j_table, lr0]
  fin_cases j <;> norm_num [slot, fibre, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem ggr0 (j : Fin 24) : (G * G) 0 j = 0 := by
  simp [Matrix.mul_apply, gr0]
theorem g3r0 (j : Fin 24) : ((G * G) * G) 0 j = 0 := by
  simp [Matrix.mul_apply, gr0]
theorem g4r0 (j : Fin 24) : ((G * G) * (G * G)) 0 j = 0 := by
  simp [Matrix.mul_apply, gr0]

theorem lamrow0 (j : Fin 48) : Λ 0 j = if j = 0 then 1 else 0 := by
  refine Fin.addCases (motive := fun t : Fin (24+24) => Λ 0 t = if t = 0 then 1 else 0)
    (fun c : Fin 24 => ?_) (fun c : Fin 24 => ?_) j
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM
      (Fin.castAdd 24 0) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    fin_cases c <;> norm_num [ggr0, g4r0, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM
      (Fin.castAdd 24 0) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    fin_cases c <;> norm_num [gr0, g3r0, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lamcol0 (j : Fin 48) : Λ j 0 = if j = 0 then 1 else 0 := by
  have h := congrArg (fun M : Matrix (Fin 48) (Fin 48) ℝ => M 0 j)
    CPhysUnitLambda145.Lambda_symmetric
  change Λ j 0 = Λ 0 j at h
  rw [h, lamrow0]

theorem msrow0 (j : Fin 48) :
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 0 j =
      if j = 0 then 1 else 0 := by
  refine Fin.addCases (motive := fun t : Fin (24+24) =>
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 0 t = if t = 0 then 1 else 0)
    (fun c : Fin 24 => ?_) (fun c : Fin 24 => ?_) j
  · change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 0) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.mode_square_rr]
    fin_cases c <;> norm_num [ggr0, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 0) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.mode_square_ri]
    fin_cases c <;> norm_num [gr0, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem la00 (z : ℝ) : (Λ * A48 z) 0 0 = A48 z 0 0 := by
  simp [Matrix.mul_apply, lamrow0]
theorem al00 (z : ℝ) : (A48 z * Λ) 0 0 = A48 z 0 0 := by
  simp [Matrix.mul_apply, lamcol0]
end S57R656
