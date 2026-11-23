import Dense14Data
open KWCPhys363
open scoped Matrix BigOperators
set_option autoImplicit false
namespace CPhysUnit557DenseRows14Polynomial279

theorem gg_0 (c : Fin 24) : (G * G) 0 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [CPhysUnit557Rows12_13Clearing272Core.G_row_0]
  simp [ite_mul, CPhysUnit557Rows12_13Clearing272Core.G_row_0] <;> split_ifs <;> norm_num

theorem ggg_0 (c : Fin 24) : ((G * G) * G) 0 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [gg_0]
  simp [ite_mul, CPhysUnit557Rows12_13Clearing272Core.G_row_0] <;> split_ifs <;> norm_num

theorem gggg_0 (c : Fin 24) : ((G * G) * (G * G)) 0 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [gg_0]
  simp [ite_mul, CPhysUnit557Rows12_13Clearing272Core.G_row_0] <;> split_ifs <;> norm_num

theorem lam_0 (j : Fin 48) : Λ 0 j = (if j = 0 then 1 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (0 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    simp only [gg_0, ggg_0, gggg_0, CPhysUnit557Rows12_13Clearing272Core.G_row_0]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (0 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    simp only [gg_0, ggg_0, gggg_0, CPhysUnit557Rows12_13Clearing272Core.G_row_0]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_24 (j : Fin 48) : Λ 24 j = (if j = 24 then 1 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (0 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    simp only [gg_0, ggg_0, gggg_0, CPhysUnit557Rows12_13Clearing272Core.G_row_0]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (0 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    simp only [gg_0, ggg_0, gggg_0, CPhysUnit557Rows12_13Clearing272Core.G_row_0]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem gg_3 (c : Fin 24) : (G * G) 3 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [CPhysUnit557Rows12_13Clearing272Core.G_row_3]
  simp [ite_mul, CPhysUnit557Rows12_13Clearing272Core.G_row_3] <;> split_ifs <;> norm_num

theorem ggg_3 (c : Fin 24) : ((G * G) * G) 3 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [gg_3]
  simp [ite_mul, CPhysUnit557Rows12_13Clearing272Core.G_row_3] <;> split_ifs <;> norm_num

theorem gggg_3 (c : Fin 24) : ((G * G) * (G * G)) 3 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [gg_3]
  simp [ite_mul, CPhysUnit557Rows12_13Clearing272Core.G_row_3] <;> split_ifs <;> norm_num

theorem lam_3 (j : Fin 48) : Λ 3 j = (if j = 3 then 1 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (3 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    simp only [gg_3, ggg_3, gggg_3, CPhysUnit557Rows12_13Clearing272Core.G_row_3]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (3 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    simp only [gg_3, ggg_3, gggg_3, CPhysUnit557Rows12_13Clearing272Core.G_row_3]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_27 (j : Fin 48) : Λ 27 j = (if j = 27 then 1 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (3 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    simp only [gg_3, ggg_3, gggg_3, CPhysUnit557Rows12_13Clearing272Core.G_row_3]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (3 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    simp only [gg_3, ggg_3, gggg_3, CPhysUnit557Rows12_13Clearing272Core.G_row_3]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem gg_9 (c : Fin 24) : (G * G) 9 c = (if c = 9 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [CPhysUnit557Rows12_13Clearing272Core.G_row_9]
  simp [ite_mul, CPhysUnit557Rows12_13Clearing272Core.G_row_18] <;> split_ifs <;> norm_num

theorem ggg_9 (c : Fin 24) : ((G * G) * G) 9 c = (if c = 18 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_9]
  simp [ite_mul, CPhysUnit557Rows12_13Clearing272Core.G_row_9] <;> split_ifs <;> norm_num

theorem gggg_9 (c : Fin 24) : ((G * G) * (G * G)) 9 c = (if c = 9 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_9]
  simp [ite_mul, gg_9] <;> split_ifs <;> norm_num

theorem lam_9 (j : Fin 48) : Λ 9 j = (if j = 9 then 1 else 0) + (if j = 42 then -1 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    simp only [gg_9, ggg_9, gggg_9, CPhysUnit557Rows12_13Clearing272Core.G_row_9]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    simp only [gg_9, ggg_9, gggg_9, CPhysUnit557Rows12_13Clearing272Core.G_row_9]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_33 (j : Fin 48) : Λ 33 j = (if j = 33 then 1 else 0) + (if j = 18 then 1 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    simp only [gg_9, ggg_9, gggg_9, CPhysUnit557Rows12_13Clearing272Core.G_row_9]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    simp only [gg_9, ggg_9, gggg_9, CPhysUnit557Rows12_13Clearing272Core.G_row_9]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem gg_13 (c : Fin 24) : (G * G) 13 c = (if c = 13 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [CPhysUnit557Rows14_15Core272.G_row_13]
  simp [ite_mul, CPhysUnit557Rows14_15Core272.G_row_14] <;> split_ifs <;> norm_num

theorem ggg_13 (c : Fin 24) : ((G * G) * G) 13 c = (if c = 14 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_13]
  simp [ite_mul, CPhysUnit557Rows14_15Core272.G_row_13] <;> split_ifs <;> norm_num

theorem gggg_13 (c : Fin 24) : ((G * G) * (G * G)) 13 c = (if c = 13 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_13]
  simp [ite_mul, gg_13] <;> split_ifs <;> norm_num

theorem lam_13 (j : Fin 48) : Λ 13 j = (if j = 13 then 1 else 0) + (if j = 38 then -1 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (13 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    simp only [gg_13, ggg_13, gggg_13, CPhysUnit557Rows14_15Core272.G_row_13]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (13 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    simp only [gg_13, ggg_13, gggg_13, CPhysUnit557Rows14_15Core272.G_row_13]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_37 (j : Fin 48) : Λ 37 j = (if j = 37 then 1 else 0) + (if j = 14 then 1 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (13 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    simp only [gg_13, ggg_13, gggg_13, CPhysUnit557Rows14_15Core272.G_row_13]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (13 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    simp only [gg_13, ggg_13, gggg_13, CPhysUnit557Rows14_15Core272.G_row_13]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem gg_14 (c : Fin 24) : (G * G) 14 c = (if c = 14 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [CPhysUnit557Rows14_15Core272.G_row_14]
  simp [ite_mul, CPhysUnit557Rows14_15Core272.G_row_13] <;> split_ifs <;> norm_num

theorem ggg_14 (c : Fin 24) : ((G * G) * G) 14 c = (if c = 13 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_14]
  simp [ite_mul, CPhysUnit557Rows14_15Core272.G_row_14] <;> split_ifs <;> norm_num

theorem gggg_14 (c : Fin 24) : ((G * G) * (G * G)) 14 c = (if c = 14 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_14]
  simp [ite_mul, gg_14] <;> split_ifs <;> norm_num

theorem lam_14 (j : Fin 48) : Λ 14 j = (if j = 14 then 1 else 0) + (if j = 37 then 1 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (14 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    simp only [gg_14, ggg_14, gggg_14, CPhysUnit557Rows14_15Core272.G_row_14]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (14 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    simp only [gg_14, ggg_14, gggg_14, CPhysUnit557Rows14_15Core272.G_row_14]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_38 (j : Fin 48) : Λ 38 j = (if j = 38 then 1 else 0) + (if j = 13 then -1 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (14 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    simp only [gg_14, ggg_14, gggg_14, CPhysUnit557Rows14_15Core272.G_row_14]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (14 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    simp only [gg_14, ggg_14, gggg_14, CPhysUnit557Rows14_15Core272.G_row_14]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem gg_16 (c : Fin 24) : (G * G) 16 c = (if c = 16 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [CPhysUnit557Rows12_13Clearing272Core.G_row_16]
  simp [ite_mul, CPhysUnit557Rows12_13Clearing272Core.G_row_17] <;> split_ifs <;> norm_num

theorem ggg_16 (c : Fin 24) : ((G * G) * G) 16 c = (if c = 17 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_16]
  simp [ite_mul, CPhysUnit557Rows12_13Clearing272Core.G_row_16] <;> split_ifs <;> norm_num

theorem gggg_16 (c : Fin 24) : ((G * G) * (G * G)) 16 c = (if c = 16 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_16]
  simp [ite_mul, gg_16] <;> split_ifs <;> norm_num

theorem lam_16 (j : Fin 48) : Λ 16 j = (if j = 16 then 1 else 0) + (if j = 41 then -1 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (16 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    simp only [gg_16, ggg_16, gggg_16, CPhysUnit557Rows12_13Clearing272Core.G_row_16]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (16 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    simp only [gg_16, ggg_16, gggg_16, CPhysUnit557Rows12_13Clearing272Core.G_row_16]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_40 (j : Fin 48) : Λ 40 j = (if j = 40 then 1 else 0) + (if j = 17 then 1 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (16 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    simp only [gg_16, ggg_16, gggg_16, CPhysUnit557Rows12_13Clearing272Core.G_row_16]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (16 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    simp only [gg_16, ggg_16, gggg_16, CPhysUnit557Rows12_13Clearing272Core.G_row_16]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem gg_17 (c : Fin 24) : (G * G) 17 c = (if c = 17 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [CPhysUnit557Rows12_13Clearing272Core.G_row_17]
  simp [ite_mul, CPhysUnit557Rows12_13Clearing272Core.G_row_16] <;> split_ifs <;> norm_num

theorem ggg_17 (c : Fin 24) : ((G * G) * G) 17 c = (if c = 16 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_17]
  simp [ite_mul, CPhysUnit557Rows12_13Clearing272Core.G_row_17] <;> split_ifs <;> norm_num

theorem gggg_17 (c : Fin 24) : ((G * G) * (G * G)) 17 c = (if c = 17 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_17]
  simp [ite_mul, gg_17] <;> split_ifs <;> norm_num

theorem lam_17 (j : Fin 48) : Λ 17 j = (if j = 17 then 1 else 0) + (if j = 40 then 1 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (17 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    simp only [gg_17, ggg_17, gggg_17, CPhysUnit557Rows12_13Clearing272Core.G_row_17]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (17 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    simp only [gg_17, ggg_17, gggg_17, CPhysUnit557Rows12_13Clearing272Core.G_row_17]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_41 (j : Fin 48) : Λ 41 j = (if j = 41 then 1 else 0) + (if j = 16 then -1 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (17 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    simp only [gg_17, ggg_17, gggg_17, CPhysUnit557Rows12_13Clearing272Core.G_row_17]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (17 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    simp only [gg_17, ggg_17, gggg_17, CPhysUnit557Rows12_13Clearing272Core.G_row_17]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem gg_18 (c : Fin 24) : (G * G) 18 c = (if c = 18 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [CPhysUnit557Rows12_13Clearing272Core.G_row_18]
  simp [ite_mul, CPhysUnit557Rows12_13Clearing272Core.G_row_9] <;> split_ifs <;> norm_num

theorem ggg_18 (c : Fin 24) : ((G * G) * G) 18 c = (if c = 9 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_18]
  simp [ite_mul, CPhysUnit557Rows12_13Clearing272Core.G_row_18] <;> split_ifs <;> norm_num

theorem gggg_18 (c : Fin 24) : ((G * G) * (G * G)) 18 c = (if c = 18 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [gg_18]
  simp [ite_mul, gg_18] <;> split_ifs <;> norm_num

theorem lam_18 (j : Fin 48) : Λ 18 j = (if j = 18 then 1 else 0) + (if j = 33 then 1 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (18 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    simp only [gg_18, ggg_18, gggg_18, CPhysUnit557Rows12_13Clearing272Core.G_row_18]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (18 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    simp only [gg_18, ggg_18, gggg_18, CPhysUnit557Rows12_13Clearing272Core.G_row_18]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem lam_42 (j : Fin 48) : Λ 42 j = (if j = 42 then 1 else 0) + (if j = 9 then -1 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (18 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    simp only [gg_18, ggg_18, gggg_18, CPhysUnit557Rows12_13Clearing272Core.G_row_18]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (18 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    simp only [gg_18, ggg_18, gggg_18, CPhysUnit557Rows12_13Clearing272Core.G_row_18]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mode_14 (j : Fin 48) : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 14 j = (if j = 14 then 2 else 0) + (if j = 37 then 2 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j

  · change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (14 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.mode_square_rr]
    simp only [gg_14, CPhysUnit557Rows14_15Core272.G_row_14]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (14 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.mode_square_ri]
    simp only [gg_14, CPhysUnit557Rows14_15Core272.G_row_14]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mode_38 (j : Fin 48) : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 38 j = (if j = 38 then 2 else 0) + (if j = 13 then -2 else 0) := by
  refine Fin.addCases (m := 24) (n := 24) (fun c => ?_) (fun c => ?_) j

  · change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (14 : Fin 24)) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.mode_square_ir]
    simp only [gg_14, CPhysUnit557Rows14_15Core272.G_row_14]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (14 : Fin 24)) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.mode_square_ii]
    simp only [gg_14, CPhysUnit557Rows14_15Core272.G_row_14]
    fin_cases c <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

end CPhysUnit557DenseRows14Polynomial279
