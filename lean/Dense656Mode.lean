import Dense656Basic
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace MW43Dense18Data656
open CPhysUnit557Rows18_19Clearing272 CPhysUnit557ModeBlockCompression275

-- Apply the accepted block identities before splitting any finite coordinates.
theorem lambda18_left (c : Fin 24) :
    Λ (Fin.castAdd 24 18) (Fin.castAdd 24 c) = if c = 18 then 1 else 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM
    (Fin.castAdd 24 18) (Fin.castAdd 24 c) = _
  rw [lambda_rr]
  simp only [gsq_18, gfour_18]
  by_cases hc : c = 18 <;> simp [hc, eq_comm]

theorem lambda18_right (c : Fin 24) :
    Λ (Fin.castAdd 24 18) (Fin.natAdd 24 c) = if c = 9 then 1 else 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM
    (Fin.castAdd 24 18) (Fin.natAdd 24 c) = _
  rw [lambda_ri]
  simp only [G_row_18, gcube_18]
  by_cases hc : c = 9 <;> norm_num [hc]

theorem mode18_diag :
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 18 18 = 2 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
    (Fin.castAdd 24 18) (Fin.castAdd 24 18) = 2
  rw [mode_square_rr]
  norm_num [gsq_18]

theorem lambda18_row (j : Fin (24+24)) :
    Λ 18 j = (if j = 18 then 1 else 0) + (if j = 33 then 1 else 0) := by
  refine Fin.addCases ?_ ?_ j
  · intro c
    change Λ (Fin.castAdd 24 18) (Fin.castAdd 24 c) = _
    rw [lambda18_left]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · intro c
    change Λ (Fin.castAdd 24 18) (Fin.natAdd 24 c) = _
    rw [lambda18_right]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lambda_col18 (r : Fin (24+24)) : Λ r 18 = Λ 18 r := by
  exact congrFun (congrFun CPhysUnitLambda145.Lambda_symmetric 18) r

end MW43Dense18Data656
