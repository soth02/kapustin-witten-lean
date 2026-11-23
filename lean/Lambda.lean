import Defs
import Sparse
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace IR307
open CPhysUnit557ModeBlockCompression275
theorem lm_1_1 : lm 1 1 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr1, g2r1, g3r1, g4r1, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_1_5 : lm 1 5 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr1, g2r1, g3r1, g4r1, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_1_10 : lm 1 10 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr1, g2r1, g3r1, g4r1, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_1_15 : lm 1 15 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr1, g2r1, g3r1, g4r1, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_1_20 : lm 1 20 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (1 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr1, g2r1, g3r1, g4r1, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_5_1 : lm 5 1 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr5, g2r5, g3r5, g4r5, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_5_5 : lm 5 5 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr5, g2r5, g3r5, g4r5, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_5_10 : lm 5 10 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr5, g2r5, g3r5, g4r5, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_5_15 : lm 5 15 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr5, g2r5, g3r5, g4r5, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_5_20 : lm 5 20 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (5 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr5, g2r5, g3r5, g4r5, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_10_1 : lm 10 1 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr10, g2r10, g3r10, g4r10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_10_5 : lm 10 5 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr10, g2r10, g3r10, g4r10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_10_10 : lm 10 10 = (3 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr10, g2r10, g3r10, g4r10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_10_15 : lm 10 15 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr10, g2r10, g3r10, g4r10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_10_20 : lm 10 20 = (-1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr10, g2r10, g3r10, g4r10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_15_1 : lm 15 1 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr15, g2r15, g3r15, g4r15, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_15_5 : lm 15 5 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr15, g2r15, g3r15, g4r15, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_15_10 : lm 15 10 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr15, g2r15, g3r15, g4r15, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_15_15 : lm 15 15 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr15, g2r15, g3r15, g4r15, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_15_20 : lm 15 20 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (15 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr15, g2r15, g3r15, g4r15, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_20_1 : lm 20 1 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr20, g2r20, g3r20, g4r20, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_20_5 : lm 20 5 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr20, g2r20, g3r20, g4r20, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_20_10 : lm 20 10 = (-1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr20, g2r20, g3r20, g4r20, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_20_15 : lm 20 15 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr20, g2r20, g3r20, g4r20, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_20_20 : lm 20 20 = (3 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [lambda_rr]
  norm_num [gr20, g2r20, g3r20, g4r20, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_0 : lm 26 0 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_1 : lm 26 1 = -1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_2 : lm 26 2 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_3 : lm 26 3 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_4 : lm 26 4 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_5 : lm 26 5 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_6 : lm 26 6 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_7 : lm 26 7 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_8 : lm 26 8 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_9 : lm 26 9 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_10 : lm 26 10 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_11 : lm 26 11 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_12 : lm 26 12 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_13 : lm 26 13 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_14 : lm 26 14 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_15 : lm 26 15 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_16 : lm 26 16 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_17 : lm 26 17 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_18 : lm 26 18 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_19 : lm 26 19 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_20 : lm 26 20 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_21 : lm 26 21 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_22 : lm 26 22 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_23 : lm 26 23 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_24 : lm 26 24 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_25 : lm 26 25 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_26 : lm 26 26 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_27 : lm 26 27 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_28 : lm 26 28 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_29 : lm 26 29 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_30 : lm 26 30 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_31 : lm 26 31 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_32 : lm 26 32 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_33 : lm 26 33 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_34 : lm 26 34 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_35 : lm 26 35 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_36 : lm 26 36 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_37 : lm 26 37 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_38 : lm 26 38 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_39 : lm 26 39 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_40 : lm 26 40 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_41 : lm 26 41 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_42 : lm 26 42 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_43 : lm 26 43 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_44 : lm 26 44 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_45 : lm 26 45 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_46 : lm 26 46 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_26_47 : lm 26 47 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (2 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = _
  rw [lambda_ii]
  norm_num [gr2, g2r2, g3r2, g4r2, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_28_1 : lm 28 1 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr4, g2r4, g3r4, g4r4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_28_5 : lm 28 5 = 1 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr4, g2r4, g3r4, g4r4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_28_10 : lm 28 10 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr4, g2r4, g3r4, g4r4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_28_15 : lm 28 15 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr4, g2r4, g3r4, g4r4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_28_20 : lm 28 20 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (4 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr4, g2r4, g3r4, g4r4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_35_1 : lm 35 1 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr11, g2r11, g3r11, g4r11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_35_5 : lm 35 5 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr11, g2r11, g3r11, g4r11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_35_10 : lm 35 10 = (-1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr11, g2r11, g3r11, g4r11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_35_15 : lm 35 15 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr11, g2r11, g3r11, g4r11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_35_20 : lm 35 20 = (1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (11 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr11, g2r11, g3r11, g4r11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_36_1 : lm 36 1 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr12, g2r12, g3r12, g4r12, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_36_5 : lm 36 5 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr12, g2r12, g3r12, g4r12, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_36_10 : lm 36 10 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr12, g2r12, g3r12, g4r12, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_36_15 : lm 36 15 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr12, g2r12, g3r12, g4r12, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_36_20 : lm 36 20 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (12 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr12, g2r12, g3r12, g4r12, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_43_1 : lm 43 1 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr19, g2r19, g3r19, g4r19, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_43_5 : lm 43 5 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr19, g2r19, g3r19, g4r19, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_43_10 : lm 43 10 = (-1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr19, g2r19, g3r19, g4r19, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_43_15 : lm 43 15 = 0 := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr19, g2r19, g3r19, g4r19, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem lm_43_20 : lm 43 20 = (1 / 2 : ℝ) := by
  change (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (19 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
  rw [lambda_ir]
  norm_num [gr19, g2r19, g3r19, g4r19, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
end IR307
