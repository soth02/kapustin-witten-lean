import D11Port657Powers
import D11Port657Physical
open KWCPhys363
open scoped Matrix BigOperators
set_option autoImplicit false
namespace CPhysUnit557DenseRows11Polynomial657
open CPhysUnit557ModeBlockCompression275
theorem lam_1 (j : Fin 48) : Λ 1 j = (if j = 1 then 1 else 0) + (if j = 26 then (-1) else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_rr]
    simp only [gg_1, ggg_1, gggg_1, CPhysUnit557Rows10_11Clearing272.G_row_1]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ri]
    simp only [gg_1, ggg_1, gggg_1, CPhysUnit557Rows10_11Clearing272.G_row_1]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_25 (j : Fin 48) : Λ 25 j = (if j = 2 then 1 else 0) + (if j = 25 then 1 else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_ir]
    simp only [gg_1, ggg_1, gggg_1, CPhysUnit557Rows10_11Clearing272.G_row_1]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ii]
    simp only [gg_1, ggg_1, gggg_1, CPhysUnit557Rows10_11Clearing272.G_row_1]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_2 (j : Fin 48) : Λ 2 j = (if j = 2 then 1 else 0) + (if j = 25 then 1 else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_rr]
    simp only [gg_2, ggg_2, gggg_2, CPhysUnit557Rows10_11Clearing272.G_row_2]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ri]
    simp only [gg_2, ggg_2, gggg_2, CPhysUnit557Rows10_11Clearing272.G_row_2]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_26 (j : Fin 48) : Λ 26 j = (if j = 1 then (-1) else 0) + (if j = 26 then 1 else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_ir]
    simp only [gg_2, ggg_2, gggg_2, CPhysUnit557Rows10_11Clearing272.G_row_2]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ii]
    simp only [gg_2, ggg_2, gggg_2, CPhysUnit557Rows10_11Clearing272.G_row_2]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_4 (j : Fin 48) : Λ 4 j = (if j = 4 then 1 else 0) + (if j = 29 then (-1) else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_rr]
    simp only [gg_4, ggg_4, gggg_4, CPhysUnit557Rows10_11Clearing272.G_row_4]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ri]
    simp only [gg_4, ggg_4, gggg_4, CPhysUnit557Rows10_11Clearing272.G_row_4]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_28 (j : Fin 48) : Λ 28 j = (if j = 5 then 1 else 0) + (if j = 28 then 1 else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_ir]
    simp only [gg_4, ggg_4, gggg_4, CPhysUnit557Rows10_11Clearing272.G_row_4]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ii]
    simp only [gg_4, ggg_4, gggg_4, CPhysUnit557Rows10_11Clearing272.G_row_4]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_5 (j : Fin 48) : Λ 5 j = (if j = 5 then 1 else 0) + (if j = 28 then 1 else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_rr]
    simp only [gg_5, ggg_5, gggg_5, CPhysUnit557Rows10_11Clearing272.G_row_5]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ri]
    simp only [gg_5, ggg_5, gggg_5, CPhysUnit557Rows10_11Clearing272.G_row_5]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_29 (j : Fin 48) : Λ 29 j = (if j = 4 then (-1) else 0) + (if j = 29 then 1 else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_ir]
    simp only [gg_5, ggg_5, gggg_5, CPhysUnit557Rows10_11Clearing272.G_row_5]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ii]
    simp only [gg_5, ggg_5, gggg_5, CPhysUnit557Rows10_11Clearing272.G_row_5]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_10 (j : Fin 48) : Λ 10 j = (if j = 10 then (3 / 2 : ℝ) else 0) + (if j = 20 then (-1 / 2 : ℝ) else 0) + (if j = 35 then (-1 / 2 : ℝ) else 0) + (if j = 43 then (-1 / 2 : ℝ) else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_rr]
    simp only [gg_10, ggg_10, gggg_10, CPhysUnit557Rows10_11Clearing272.G_row_10]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ri]
    simp only [gg_10, ggg_10, gggg_10, CPhysUnit557Rows10_11Clearing272.G_row_10]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_34 (j : Fin 48) : Λ 34 j = (if j = 11 then (1 / 2 : ℝ) else 0) + (if j = 19 then (1 / 2 : ℝ) else 0) + (if j = 34 then (3 / 2 : ℝ) else 0) + (if j = 44 then (-1 / 2 : ℝ) else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_ir]
    simp only [gg_10, ggg_10, gggg_10, CPhysUnit557Rows10_11Clearing272.G_row_10]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ii]
    simp only [gg_10, ggg_10, gggg_10, CPhysUnit557Rows10_11Clearing272.G_row_10]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_11 (j : Fin 48) : Λ 11 j = (if j = 11 then (3 / 2 : ℝ) else 0) + (if j = 19 then (1 / 2 : ℝ) else 0) + (if j = 34 then (1 / 2 : ℝ) else 0) + (if j = 44 then (-1 / 2 : ℝ) else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_rr]
    simp only [gg_11, ggg_11, gggg_11, CPhysUnit557Rows10_11Clearing272.G_row_11]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ri]
    simp only [gg_11, ggg_11, gggg_11, CPhysUnit557Rows10_11Clearing272.G_row_11]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_35 (j : Fin 48) : Λ 35 j = (if j = 10 then (-1 / 2 : ℝ) else 0) + (if j = 20 then (1 / 2 : ℝ) else 0) + (if j = 35 then (3 / 2 : ℝ) else 0) + (if j = 43 then (1 / 2 : ℝ) else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_ir]
    simp only [gg_11, ggg_11, gggg_11, CPhysUnit557Rows10_11Clearing272.G_row_11]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ii]
    simp only [gg_11, ggg_11, gggg_11, CPhysUnit557Rows10_11Clearing272.G_row_11]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_12 (j : Fin 48) : Λ 12 j = (if j = 12 then 1 else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_rr]
    simp only [gg_12, ggg_12, gggg_12, CPhysUnit557Rows10_11Clearing272.G_row_12]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ri]
    simp only [gg_12, ggg_12, gggg_12, CPhysUnit557Rows10_11Clearing272.G_row_12]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_36 (j : Fin 48) : Λ 36 j = (if j = 36 then 1 else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_ir]
    simp only [gg_12, ggg_12, gggg_12, CPhysUnit557Rows10_11Clearing272.G_row_12]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ii]
    simp only [gg_12, ggg_12, gggg_12, CPhysUnit557Rows10_11Clearing272.G_row_12]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_15 (j : Fin 48) : Λ 15 j = (if j = 15 then 1 else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_rr]
    simp only [gg_15, ggg_15, gggg_15, CPhysUnit557Rows10_11Clearing272.G_row_15]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ri]
    simp only [gg_15, ggg_15, gggg_15, CPhysUnit557Rows10_11Clearing272.G_row_15]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_39 (j : Fin 48) : Λ 39 j = (if j = 39 then 1 else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_ir]
    simp only [gg_15, ggg_15, gggg_15, CPhysUnit557Rows10_11Clearing272.G_row_15]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ii]
    simp only [gg_15, ggg_15, gggg_15, CPhysUnit557Rows10_11Clearing272.G_row_15]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_19 (j : Fin 48) : Λ 19 j = (if j = 11 then (1 / 2 : ℝ) else 0) + (if j = 19 then (3 / 2 : ℝ) else 0) + (if j = 34 then (1 / 2 : ℝ) else 0) + (if j = 44 then (-1 / 2 : ℝ) else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_rr]
    simp only [gg_19, ggg_19, gggg_19, CPhysUnit557Rows10_11Clearing272.G_row_19]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ri]
    simp only [gg_19, ggg_19, gggg_19, CPhysUnit557Rows10_11Clearing272.G_row_19]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_43 (j : Fin 48) : Λ 43 j = (if j = 10 then (-1 / 2 : ℝ) else 0) + (if j = 20 then (1 / 2 : ℝ) else 0) + (if j = 35 then (1 / 2 : ℝ) else 0) + (if j = 43 then (3 / 2 : ℝ) else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_ir]
    simp only [gg_19, ggg_19, gggg_19, CPhysUnit557Rows10_11Clearing272.G_row_19]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ii]
    simp only [gg_19, ggg_19, gggg_19, CPhysUnit557Rows10_11Clearing272.G_row_19]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_20 (j : Fin 48) : Λ 20 j = (if j = 10 then (-1 / 2 : ℝ) else 0) + (if j = 20 then (3 / 2 : ℝ) else 0) + (if j = 35 then (1 / 2 : ℝ) else 0) + (if j = 43 then (1 / 2 : ℝ) else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_rr]
    simp only [gg_20, ggg_20, gggg_20, CPhysUnit557Rows10_11Clearing272.G_row_20]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ri]
    simp only [gg_20, ggg_20, gggg_20, CPhysUnit557Rows10_11Clearing272.G_row_20]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem lam_44 (j : Fin 48) : Λ 44 j = (if j = 11 then (-1 / 2 : ℝ) else 0) + (if j = 19 then (-1 / 2 : ℝ) else 0) + (if j = 34 then (-1 / 2 : ℝ) else 0) + (if j = 44 then (3 / 2 : ℝ) else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change Λ (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [Λ, lambda_ir]
    simp only [gg_20, ggg_20, gggg_20, CPhysUnit557Rows10_11Clearing272.G_row_20]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change Λ (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [Λ, lambda_ii]
    simp only [gg_20, ggg_20, gggg_20, CPhysUnit557Rows10_11Clearing272.G_row_20]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
end CPhysUnit557DenseRows11Polynomial657
open KWCPhys363
open scoped Matrix BigOperators
set_option autoImplicit false
namespace CPhysUnit557DenseRows11Polynomial657
open CPhysUnit557ModeBlockCompression275 CPhysUnit557Rows10_11Clearing272 CPhysOutputHermitianSymmetries134
theorem mode_11 (j : Fin 48) : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 11 j = (if j = 11 then 3 else 0) + (if j = 19 then 2 else 0) + (if j = 34 then 2 else 0) + (if j = 44 then (-2) else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [mode_square_rr]
    simp only [gg_11, G_row_11]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [mode_square_ri]
    simp only [gg_11, G_row_11]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem ang_11 (j : Fin 48) : (rho (Complex.I • ((1 - Complex.I • Gc) * lift L))) 11 j = (if j = 11 then (-1) else 0) + (if j = 19 then (-1) else 0) + (if j = 34 then (-1) else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change (rho (Complex.I • ((1 - Complex.I • Gc) * lift L))) (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [rho_angular_rr]
    change CPhysUnit557Rows10_11Clearing272.GL 11 c = _
    rw [GL_row_11]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change (rho (Complex.I • ((1 - Complex.I • Gc) * lift L))) (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [rho_angular_ri]
    rw [L_row_11]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem ll_11 (j : Fin 48) : (rho (lift L * lift L)) 11 j = (if j = 11 then (-1) else 0) := by
  rw [← lift_mul]
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change (rho (lift (L * L))) (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [rho_lift_rr]
    change CPhysUnit557Rows10_11Clearing272.LL 11 c = _
    rw [LL_row_11]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change (rho (lift (L * L))) (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [rho_lift_ri]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem n_11_left657 (z : ℝ) (c : Fin 24) : (rho (lift (ZPN209.litN (2*z) (b z)))) 11 (Fin.castAdd 24 c) = (if (Fin.castAdd 24 c) = 4 then ((-256 / 3 : ℝ) * z ^ 3 + (256 / 3 : ℝ) * z ^ 5) else 0) + (if (Fin.castAdd 24 c) = 11 then (2 * z ^ 0 + 24 * z ^ 2 + 204 * z ^ 4 + 24 * z ^ 6 + 2 * z ^ 8) else 0) + (if (Fin.castAdd 24 c) = 12 then ((-2) * z ^ 0 + (-24) * z ^ 2 + 52 * z ^ 4 + (-24) * z ^ 6 + (-2) * z ^ 8) else 0) + (if (Fin.castAdd 24 c) = 19 then (2 * z ^ 0 + (-8) * z ^ 2 + (548 / 3 : ℝ) * z ^ 4 + (-8) * z ^ 6 + 2 * z ^ 8) else 0) := by
  change (rho (lift (ZPN209.litN (2*z) (b z)))) (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 c) = _
  rw [rho_lift_rr]
  rw [N_row_11]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, b] <;> ring

theorem n_11_right657 (z : ℝ) (c : Fin 24) : (rho (lift (ZPN209.litN (2*z) (b z)))) 11 (Fin.natAdd 24 c) = (if (Fin.natAdd 24 c) = 4 then ((-256 / 3 : ℝ) * z ^ 3 + (256 / 3 : ℝ) * z ^ 5) else 0) + (if (Fin.natAdd 24 c) = 11 then (2 * z ^ 0 + 24 * z ^ 2 + 204 * z ^ 4 + 24 * z ^ 6 + 2 * z ^ 8) else 0) + (if (Fin.natAdd 24 c) = 12 then ((-2) * z ^ 0 + (-24) * z ^ 2 + 52 * z ^ 4 + (-24) * z ^ 6 + (-2) * z ^ 8) else 0) + (if (Fin.natAdd 24 c) = 19 then (2 * z ^ 0 + (-8) * z ^ 2 + (548 / 3 : ℝ) * z ^ 4 + (-8) * z ^ 6 + 2 * z ^ 8) else 0) := by
  change (rho (lift (ZPN209.litN (2*z) (b z)))) (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 c) = _
  rw [rho_lift_ri]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, b] <;> ring

theorem n_11 (z : ℝ) (j : Fin 48) : (rho (lift (ZPN209.litN (2*z) (b z)))) 11 j = (if j = 4 then ((-256 / 3 : ℝ) * z ^ 3 + (256 / 3 : ℝ) * z ^ 5) else 0) + (if j = 11 then (2 * z ^ 0 + 24 * z ^ 2 + 204 * z ^ 4 + 24 * z ^ 6 + 2 * z ^ 8) else 0) + (if j = 12 then ((-2) * z ^ 0 + (-24) * z ^ 2 + 52 * z ^ 4 + (-24) * z ^ 6 + (-2) * z ^ 8) else 0) + (if j = 19 then (2 * z ^ 0 + (-8) * z ^ 2 + (548 / 3 : ℝ) * z ^ 4 + (-8) * z ^ 6 + 2 * z ^ 8) else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · exact n_11_left657 z c
  · exact n_11_right657 z c

theorem mode_35 (j : Fin 48) : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 35 j = (if j = 10 then (-2) else 0) + (if j = 20 then 2 else 0) + (if j = 35 then 3 else 0) + (if j = 43 then 2 else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [mode_square_ir]
    simp only [gg_11, G_row_11]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [mode_square_ii]
    simp only [gg_11, G_row_11]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem ang_35 (j : Fin 48) : (rho (Complex.I • ((1 - Complex.I • Gc) * lift L))) 35 j = (if j = 10 then 1 else 0) + (if j = 35 then (-1) else 0) + (if j = 43 then (-1) else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change (rho (Complex.I • ((1 - Complex.I • Gc) * lift L))) (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [rho_angular_ir]
    rw [L_row_11]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change (rho (Complex.I • ((1 - Complex.I • Gc) * lift L))) (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [rho_angular_ii]
    change CPhysUnit557Rows10_11Clearing272.GL 11 c = _
    rw [GL_row_11]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem ll_35 (j : Fin 48) : (rho (lift L * lift L)) 35 j = (if j = 35 then (-1) else 0) := by
  rw [← lift_mul]
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · change (rho (lift (L * L))) (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [rho_lift_ir]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
  · change (rho (lift (L * L))) (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [rho_lift_ii]
    change CPhysUnit557Rows10_11Clearing272.LL 11 c = _
    rw [LL_row_11]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.val_natCast, Fin.coe_ofNat_eq_mod]
theorem n_35_left657 (z : ℝ) (c : Fin 24) : (rho (lift (ZPN209.litN (2*z) (b z)))) 35 (Fin.castAdd 24 c) = (if (Fin.castAdd 24 c) = 28 then ((-256 / 3 : ℝ) * z ^ 3 + (256 / 3 : ℝ) * z ^ 5) else 0) + (if (Fin.castAdd 24 c) = 35 then (2 * z ^ 0 + 24 * z ^ 2 + 204 * z ^ 4 + 24 * z ^ 6 + 2 * z ^ 8) else 0) + (if (Fin.castAdd 24 c) = 36 then ((-2) * z ^ 0 + (-24) * z ^ 2 + 52 * z ^ 4 + (-24) * z ^ 6 + (-2) * z ^ 8) else 0) + (if (Fin.castAdd 24 c) = 43 then (2 * z ^ 0 + (-8) * z ^ 2 + (548 / 3 : ℝ) * z ^ 4 + (-8) * z ^ 6 + 2 * z ^ 8) else 0) := by
  change (rho (lift (ZPN209.litN (2*z) (b z)))) (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 c) = _
  rw [rho_lift_ir]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, b] <;> ring

theorem n_35_right657 (z : ℝ) (c : Fin 24) : (rho (lift (ZPN209.litN (2*z) (b z)))) 35 (Fin.natAdd 24 c) = (if (Fin.natAdd 24 c) = 28 then ((-256 / 3 : ℝ) * z ^ 3 + (256 / 3 : ℝ) * z ^ 5) else 0) + (if (Fin.natAdd 24 c) = 35 then (2 * z ^ 0 + 24 * z ^ 2 + 204 * z ^ 4 + 24 * z ^ 6 + 2 * z ^ 8) else 0) + (if (Fin.natAdd 24 c) = 36 then ((-2) * z ^ 0 + (-24) * z ^ 2 + 52 * z ^ 4 + (-24) * z ^ 6 + (-2) * z ^ 8) else 0) + (if (Fin.natAdd 24 c) = 43 then (2 * z ^ 0 + (-8) * z ^ 2 + (548 / 3 : ℝ) * z ^ 4 + (-8) * z ^ 6 + 2 * z ^ 8) else 0) := by
  change (rho (lift (ZPN209.litN (2*z) (b z)))) (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 c) = _
  rw [rho_lift_ii]
  rw [N_row_11]
  fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, b] <;> ring

theorem n_35 (z : ℝ) (j : Fin 48) : (rho (lift (ZPN209.litN (2*z) (b z)))) 35 j = (if j = 28 then ((-256 / 3 : ℝ) * z ^ 3 + (256 / 3 : ℝ) * z ^ 5) else 0) + (if j = 35 then (2 * z ^ 0 + 24 * z ^ 2 + 204 * z ^ 4 + 24 * z ^ 6 + 2 * z ^ 8) else 0) + (if j = 36 then ((-2) * z ^ 0 + (-24) * z ^ 2 + 52 * z ^ 4 + (-24) * z ^ 6 + (-2) * z ^ 8) else 0) + (if j = 43 then (2 * z ^ 0 + (-8) * z ^ 2 + (548 / 3 : ℝ) * z ^ 4 + (-8) * z ^ 6 + 2 * z ^ 8) else 0) := by
  induction j using Fin.addCases (m := 24) (n := 24) <;> rename_i c
  · exact n_35_left657 z c
  · exact n_35_right657 z c

end CPhysUnit557DenseRows11Polynomial657
