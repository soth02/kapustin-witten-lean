import CPhysLow074Mode2Rows00_01Core240
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows00_01Row00Port240

theorem Q_0_0 (z : ℝ) : Q z 0 0 = Pdiag z := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

  all_goals change B557.pev [81, 0, 924, 0, 5764, 0, 1124, 0, -15786, 0, 1124, 0, 5764, 0, 924, 0, 81] z = Pdiag z
  all_goals norm_num [B557.pev, Pdiag, Poff]
  all_goals ring

theorem Q_0_1 (z : ℝ) : Q z 0 1 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_2 (z : ℝ) : Q z 0 2 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_3 (z : ℝ) : Q z 0 3 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_4 (z : ℝ) : Q z 0 4 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_5 (z : ℝ) : Q z 0 5 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_6 (z : ℝ) : Q z 0 6 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_7 (z : ℝ) : Q z 0 7 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_8 (z : ℝ) : Q z 0 8 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_9 (z : ℝ) : Q z 0 9 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

  all_goals change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0
  all_goals norm_num [B557.pev, Pdiag, Poff]

theorem Q_0_10 (z : ℝ) : Q z 0 10 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_11 (z : ℝ) : Q z 0 11 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_12 (z : ℝ) : Q z 0 12 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_13 (z : ℝ) : Q z 0 13 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_14 (z : ℝ) : Q z 0 14 = -Poff z := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

  all_goals change B557.pev [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] z = -Poff z
  all_goals norm_num [B557.pev, Pdiag, Poff]
  all_goals ring

theorem Q_0_15 (z : ℝ) : Q z 0 15 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_16 (z : ℝ) : Q z 0 16 = Poff z := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

  all_goals change B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z = Poff z
  all_goals norm_num [B557.pev, Pdiag, Poff]
  all_goals ring

theorem Q_0_17 (z : ℝ) : Q z 0 17 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_18 (z : ℝ) : Q z 0 18 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_19 (z : ℝ) : Q z 0 19 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_20 (z : ℝ) : Q z 0 20 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_21 (z : ℝ) : Q z 0 21 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_22 (z : ℝ) : Q z 0 22 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_23 (z : ℝ) : Q z 0 23 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_24 (z : ℝ) : Q z 0 24 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_25 (z : ℝ) : Q z 0 25 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_26 (z : ℝ) : Q z 0 26 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_27 (z : ℝ) : Q z 0 27 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

  all_goals change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0
  all_goals norm_num [B557.pev, Pdiag, Poff]

theorem Q_0_28 (z : ℝ) : Q z 0 28 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_29 (z : ℝ) : Q z 0 29 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_30 (z : ℝ) : Q z 0 30 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_31 (z : ℝ) : Q z 0 31 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_32 (z : ℝ) : Q z 0 32 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_33 (z : ℝ) : Q z 0 33 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_34 (z : ℝ) : Q z 0 34 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_35 (z : ℝ) : Q z 0 35 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_36 (z : ℝ) : Q z 0 36 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_37 (z : ℝ) : Q z 0 37 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

  all_goals change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0
  all_goals norm_num [B557.pev, Pdiag, Poff]

theorem Q_0_38 (z : ℝ) : Q z 0 38 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_39 (z : ℝ) : Q z 0 39 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_40 (z : ℝ) : Q z 0 40 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_41 (z : ℝ) : Q z 0 41 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

  all_goals change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0
  all_goals norm_num [B557.pev, Pdiag, Poff]

theorem Q_0_42 (z : ℝ) : Q z 0 42 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

  all_goals change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0
  all_goals norm_num [B557.pev, Pdiag, Poff]

theorem Q_0_43 (z : ℝ) : Q z 0 43 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_44 (z : ℝ) : Q z 0 44 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_45 (z : ℝ) : Q z 0 45 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_46 (z : ℝ) : Q z 0 46 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_0_47 (z : ℝ) : Q z 0 47 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_0 (z : ℝ) : Q z 24 0 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_1 (z : ℝ) : Q z 24 1 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_2 (z : ℝ) : Q z 24 2 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_3 (z : ℝ) : Q z 24 3 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

  all_goals change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0
  all_goals norm_num [B557.pev, Pdiag, Poff]

theorem Q_24_4 (z : ℝ) : Q z 24 4 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_5 (z : ℝ) : Q z 24 5 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_6 (z : ℝ) : Q z 24 6 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_7 (z : ℝ) : Q z 24 7 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_8 (z : ℝ) : Q z 24 8 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_9 (z : ℝ) : Q z 24 9 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_10 (z : ℝ) : Q z 24 10 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_11 (z : ℝ) : Q z 24 11 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_12 (z : ℝ) : Q z 24 12 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_13 (z : ℝ) : Q z 24 13 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

  all_goals change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0
  all_goals norm_num [B557.pev, Pdiag, Poff]

theorem Q_24_14 (z : ℝ) : Q z 24 14 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_15 (z : ℝ) : Q z 24 15 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_16 (z : ℝ) : Q z 24 16 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_17 (z : ℝ) : Q z 24 17 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

  all_goals change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0
  all_goals norm_num [B557.pev, Pdiag, Poff]

theorem Q_24_18 (z : ℝ) : Q z 24 18 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

  all_goals change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0
  all_goals norm_num [B557.pev, Pdiag, Poff]

theorem Q_24_19 (z : ℝ) : Q z 24 19 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_20 (z : ℝ) : Q z 24 20 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_21 (z : ℝ) : Q z 24 21 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_22 (z : ℝ) : Q z 24 22 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_23 (z : ℝ) : Q z 24 23 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_24 (z : ℝ) : Q z 24 24 = Pdiag z := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

  all_goals change B557.pev [81, 0, 924, 0, 5764, 0, 1124, 0, -15786, 0, 1124, 0, 5764, 0, 924, 0, 81] z = Pdiag z
  all_goals norm_num [B557.pev, Pdiag, Poff]
  all_goals ring

theorem Q_24_25 (z : ℝ) : Q z 24 25 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_26 (z : ℝ) : Q z 24 26 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_27 (z : ℝ) : Q z 24 27 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_28 (z : ℝ) : Q z 24 28 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_29 (z : ℝ) : Q z 24 29 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_30 (z : ℝ) : Q z 24 30 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_31 (z : ℝ) : Q z 24 31 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_32 (z : ℝ) : Q z 24 32 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_33 (z : ℝ) : Q z 24 33 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

  all_goals change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0
  all_goals norm_num [B557.pev, Pdiag, Poff]

theorem Q_24_34 (z : ℝ) : Q z 24 34 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_35 (z : ℝ) : Q z 24 35 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_36 (z : ℝ) : Q z 24 36 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_37 (z : ℝ) : Q z 24 37 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_38 (z : ℝ) : Q z 24 38 = -Poff z := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

  all_goals change B557.pev [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] z = -Poff z
  all_goals norm_num [B557.pev, Pdiag, Poff]
  all_goals ring

theorem Q_24_39 (z : ℝ) : Q z 24 39 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_40 (z : ℝ) : Q z 24 40 = Poff z := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

  all_goals change B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z = Poff z
  all_goals norm_num [B557.pev, Pdiag, Poff]
  all_goals ring

theorem Q_24_41 (z : ℝ) : Q z 24 41 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_42 (z : ℝ) : Q z 24 42 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_43 (z : ℝ) : Q z 24 43 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_44 (z : ℝ) : Q z 24 44 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_45 (z : ℝ) : Q z 24 45 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_46 (z : ℝ) : Q z 24 46 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem Q_24_47 (z : ℝ) : Q z 24 47 = 0 := by
  norm_num [Q, idx, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]


end CPhysLow074Mode2Rows00_01Row00Port240
