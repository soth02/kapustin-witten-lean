import Dense01G656
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557DenseRows01Polynomial275
theorem lam_1 (c : Fin 48) : Λ 1 c = (if c = 1 then 1 else 0) + (if c = 26 then -1 else 0) := by
  fin_cases c
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_25 (c : Fin 48) : Λ 25 c = (if c = 2 then 1 else 0) + (if c = 25 then 1 else 0) := by
  fin_cases c
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem mode_at_1_1 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 1 1 = 2 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_1_1 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 1 1 = 1 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_1_5 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 1 5 = 0 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_1_5 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 1 5 = 0 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_1_10 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 1 10 = 0 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_1_10 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 1 10 = 0 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_1_15 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 1 15 = 0 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_1_15 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 1 15 = 0 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_1_20 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 1 20 = 0 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_1_20 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 1 20 = 0 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_1_26 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 1 26 = -2 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_1_26 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 1 26 = 0 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_1_28 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 1 28 = 0 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_1_28 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 1 28 = 0 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_1_35 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 1 35 = 0 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_1_35 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 1 35 = 0 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_1_36 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 1 36 = 0 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_1_36 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 1 36 = 0 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_1_43 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 1 43 = 0 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_1_43 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 1 43 = 0 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_25_2 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 25 2 = 2 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_25_2 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 25 2 = 0 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_25_4 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 25 4 = 0 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_25_4 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 25 4 = 0 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_25_11 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 25 11 = 0 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_25_11 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 25 11 = 0 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_25_12 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 25 12 = 0 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_25_12 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 25 12 = 0 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_25_19 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 25 19 = 0 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_25_19 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 25 19 = 0 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_25_25 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 25 25 = 2 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_25_25 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 25 25 = 1 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_25_29 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 25 29 = 0 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_25_29 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 25 29 = 0 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_25_34 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 25 34 = 0 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_25_34 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 25 34 = 0 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_25_39 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 25 39 = 0 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_25_39 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 25 39 = 0 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem mode_at_25_44 : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 25 44 = 0 := by
  change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1]
theorem one_at_25_44 : (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) 25 44 = 0 := by
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.one_apply]
theorem lam_at_1_1 : Λ 1 1 = 1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_1_5 : Λ 1 5 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_1_10 : Λ 1 10 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_1_15 : Λ 1 15 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_1_20 : Λ 1 20 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_1_26 : Λ 1 26 = -1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_1_28 : Λ 1 28 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_1_35 : Λ 1 35 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_1_36 : Λ 1 36 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_1_43 : Λ 1 43 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_5_1 : Λ 5 1 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_5_5 : Λ 5 5 = 1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_5_10 : Λ 5 10 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_5_15 : Λ 5 15 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_5_20 : Λ 5 20 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_5_26 : Λ 5 26 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_5_28 : Λ 5 28 = 1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_5_35 : Λ 5 35 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_5_36 : Λ 5 36 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_5_43 : Λ 5 43 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_10_1 : Λ 10 1 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_10_5 : Λ 10 5 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_10_10 : Λ 10 10 = (3 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_10_15 : Λ 10 15 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_10_20 : Λ 10 20 = (-1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_10_26 : Λ 10 26 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_10_28 : Λ 10 28 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_10_35 : Λ 10 35 = (-1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_10_36 : Λ 10 36 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_10_43 : Λ 10 43 = (-1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_15_1 : Λ 15 1 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_15_5 : Λ 15 5 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_15_10 : Λ 15 10 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_15_15 : Λ 15 15 = 1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_15_20 : Λ 15 20 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_15_26 : Λ 15 26 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_15_28 : Λ 15 28 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_15_35 : Λ 15 35 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_15_36 : Λ 15 36 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_15_43 : Λ 15 43 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_20_1 : Λ 20 1 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_20_5 : Λ 20 5 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_20_10 : Λ 20 10 = (-1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_20_15 : Λ 20 15 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_20_20 : Λ 20 20 = (3 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_20_26 : Λ 20 26 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_20_28 : Λ 20 28 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_20_35 : Λ 20 35 = (1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_20_36 : Λ 20 36 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_20_43 : Λ 20 43 = (1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_26_1 : Λ 26 1 = -1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_26_5 : Λ 26 5 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_26_10 : Λ 26 10 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_26_15 : Λ 26 15 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_26_20 : Λ 26 20 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_26_26 : Λ 26 26 = 1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_26_28 : Λ 26 28 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_26_35 : Λ 26 35 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_26_36 : Λ 26 36 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_26_43 : Λ 26 43 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_28_1 : Λ 28 1 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_28_5 : Λ 28 5 = 1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_28_10 : Λ 28 10 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_28_15 : Λ 28 15 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_28_20 : Λ 28 20 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_28_26 : Λ 28 26 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_28_28 : Λ 28 28 = 1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_28_35 : Λ 28 35 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_28_36 : Λ 28 36 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_28_43 : Λ 28 43 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_35_1 : Λ 35 1 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_35_5 : Λ 35 5 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_35_10 : Λ 35 10 = (-1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_35_15 : Λ 35 15 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_35_20 : Λ 35 20 = (1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_35_26 : Λ 35 26 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_35_28 : Λ 35 28 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_35_35 : Λ 35 35 = (3 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_35_36 : Λ 35 36 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_35_43 : Λ 35 43 = (1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_36_1 : Λ 36 1 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_36_5 : Λ 36 5 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_36_10 : Λ 36 10 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_36_15 : Λ 36 15 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_36_20 : Λ 36 20 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_36_26 : Λ 36 26 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_36_28 : Λ 36 28 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_36_35 : Λ 36 35 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_36_36 : Λ 36 36 = 1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_36_43 : Λ 36 43 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_43_1 : Λ 43 1 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_43_5 : Λ 43 5 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_43_10 : Λ 43 10 = (-1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_43_15 : Λ 43 15 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_43_20 : Λ 43 20 = (1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_43_26 : Λ 43 26 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_43_28 : Λ 43 28 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_43_35 : Λ 43 35 = (1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_43_36 : Λ 43 36 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_43_43 : Λ 43 43 = (3 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_2_2 : Λ 2 2 = 1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_2_4 : Λ 2 4 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_2_11 : Λ 2 11 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_2_12 : Λ 2 12 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_2_19 : Λ 2 19 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_2_25 : Λ 2 25 = 1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_2_29 : Λ 2 29 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_2_34 : Λ 2 34 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_2_39 : Λ 2 39 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_2_44 : Λ 2 44 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_2, g2_2, g3_2, g4_2]
theorem lam_at_4_2 : Λ 4 2 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_4_4 : Λ 4 4 = 1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_4_11 : Λ 4 11 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_4_12 : Λ 4 12 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_4_19 : Λ 4 19 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_4_25 : Λ 4 25 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_4_29 : Λ 4 29 = -1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_4_34 : Λ 4 34 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_4_39 : Λ 4 39 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_4_44 : Λ 4 44 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (4 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_4, g2_4, g3_4, g4_4]
theorem lam_at_11_2 : Λ 11 2 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_11_4 : Λ 11 4 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_11_11 : Λ 11 11 = (3 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_11_12 : Λ 11 12 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_11_19 : Λ 11 19 = (1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_11_25 : Λ 11 25 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_11_29 : Λ 11 29 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_11_34 : Λ 11 34 = (1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_11_39 : Λ 11 39 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_11_44 : Λ 11 44 = (-1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (11 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_11, g2_11, g3_11, g4_11]
theorem lam_at_12_2 : Λ 12 2 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_12_4 : Λ 12 4 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_12_11 : Λ 12 11 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_12_12 : Λ 12 12 = 1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_12_19 : Λ 12 19 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_12_25 : Λ 12 25 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_12_29 : Λ 12 29 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_12_34 : Λ 12 34 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_12_39 : Λ 12 39 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_12_44 : Λ 12 44 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (12 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_12, g2_12, g3_12, g4_12]
theorem lam_at_19_2 : Λ 19 2 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_19_4 : Λ 19 4 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_19_11 : Λ 19 11 = (1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_19_12 : Λ 19 12 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_19_19 : Λ 19 19 = (3 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_19_25 : Λ 19 25 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_19_29 : Λ 19 29 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_19_34 : Λ 19 34 = (1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_19_39 : Λ 19 39 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_19_44 : Λ 19 44 = (-1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 (19 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_19, g2_19, g3_19, g4_19]
theorem lam_at_25_2 : Λ 25 2 = 1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_25_4 : Λ 25 4 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_25_11 : Λ 25 11 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_25_12 : Λ 25 12 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_25_19 : Λ 25 19 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_25_25 : Λ 25 25 = 1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_25_29 : Λ 25 29 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_25_34 : Λ 25 34 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_25_39 : Λ 25 39 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_25_44 : Λ 25 44 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (1 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_1, g2_1, g3_1, g4_1]
theorem lam_at_29_2 : Λ 29 2 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_29_4 : Λ 29 4 = -1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_29_11 : Λ 29 11 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_29_12 : Λ 29 12 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_29_19 : Λ 29 19 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_29_25 : Λ 29 25 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_29_29 : Λ 29 29 = 1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_29_34 : Λ 29 34 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_29_39 : Λ 29 39 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_29_44 : Λ 29 44 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (5 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_5, g2_5, g3_5, g4_5]
theorem lam_at_34_2 : Λ 34 2 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_34_4 : Λ 34 4 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_34_11 : Λ 34 11 = (1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_34_12 : Λ 34 12 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_34_19 : Λ 34 19 = (1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_34_25 : Λ 34 25 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_34_29 : Λ 34 29 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_34_34 : Λ 34 34 = (3 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_34_39 : Λ 34 39 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_34_44 : Λ 34 44 = (-1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_10, g2_10, g3_10, g4_10]
theorem lam_at_39_2 : Λ 39 2 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_39_4 : Λ 39 4 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_39_11 : Λ 39 11 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_39_12 : Λ 39 12 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_39_19 : Λ 39 19 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_39_25 : Λ 39 25 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_39_29 : Λ 39 29 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_39_34 : Λ 39 34 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_39_39 : Λ 39 39 = 1 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_39_44 : Λ 39 44 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (15 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_15, g2_15, g3_15, g4_15]
theorem lam_at_44_2 : Λ 44 2 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_44_4 : Λ 44 4 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_44_11 : Λ 44 11 = (-1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_44_12 : Λ 44 12 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_44_19 : Λ 44 19 = (-1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_44_25 : Λ 44 25 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_44_29 : Λ 44 29 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_44_34 : Λ 44 34 = (-1 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_44_39 : Λ 44 39 = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]
theorem lam_at_44_44 : Λ 44 44 = (3 / 2) := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 (20 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, g_20, g2_20, g3_20, g4_20]

end CPhysUnit557DenseRows01Polynomial275
