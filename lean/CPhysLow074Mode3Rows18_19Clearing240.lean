import CPhysLow074Mode3Rows18_19Primitives240
import CPhysLow074Mode3Rows18_19Chart240
import CPhysLow074Mode3Rows18_19Certificate240
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows18_19Clearing240
noncomputable def Er (z : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ := fun r c =>
  Fin.addCases
    (fun a => Fin.addCases (fun b => (E (hh z) a b).re) (fun b => -(E (hh z) a b).im) c)
    (fun a => Fin.addCases (fun b => (E (hh z) a b).im) (fun b => (E (hh z) a b).re) c) r
theorem entry_18_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 0 = scale z * Er z 18 0 := by
  rw [Q_18_0]
  change B557.pev [0] z = scale z * (E (hh z) 18 0).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_0, GL_18_0, LL_18_0, C4_18_0, C2_18_0, C1_18_0, C0_18_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 1 = scale z * Er z 18 1 := by
  rw [Q_18_1]
  change B557.pev [0] z = scale z * (E (hh z) 18 1).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_1, GL_18_1, LL_18_1, C4_18_1, C2_18_1, C1_18_1, C0_18_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 2 = scale z * Er z 18 2 := by
  rw [Q_18_2]
  change B557.pev [0] z = scale z * (E (hh z) 18 2).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_2, GL_18_2, LL_18_2, C4_18_2, C2_18_2, C1_18_2, C0_18_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 3 = scale z * Er z 18 3 := by
  rw [Q_18_3]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 18 3).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_3, GL_18_3, LL_18_3, C4_18_3, C2_18_3, C1_18_3, C0_18_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 4 = scale z * Er z 18 4 := by
  rw [Q_18_4]
  change B557.pev [0] z = scale z * (E (hh z) 18 4).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_4, GL_18_4, LL_18_4, C4_18_4, C2_18_4, C1_18_4, C0_18_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 5 = scale z * Er z 18 5 := by
  rw [Q_18_5]
  change B557.pev [0] z = scale z * (E (hh z) 18 5).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_5, GL_18_5, LL_18_5, C4_18_5, C2_18_5, C1_18_5, C0_18_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 6 = scale z * Er z 18 6 := by
  rw [Q_18_6]
  change B557.pev [0] z = scale z * (E (hh z) 18 6).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_6, GL_18_6, LL_18_6, C4_18_6, C2_18_6, C1_18_6, C0_18_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 7 = scale z * Er z 18 7 := by
  rw [Q_18_7]
  change B557.pev [0] z = scale z * (E (hh z) 18 7).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_7, GL_18_7, LL_18_7, C4_18_7, C2_18_7, C1_18_7, C0_18_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 8 = scale z * Er z 18 8 := by
  rw [Q_18_8]
  change B557.pev [0] z = scale z * (E (hh z) 18 8).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_8, GL_18_8, LL_18_8, C4_18_8, C2_18_8, C1_18_8, C0_18_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 9 = scale z * Er z 18 9 := by
  rw [Q_18_9]
  change B557.pev [0] z = scale z * (E (hh z) 18 9).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_9, GL_18_9, LL_18_9, C4_18_9, C2_18_9, C1_18_9, C0_18_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 10 = scale z * Er z 18 10 := by
  rw [Q_18_10]
  change B557.pev [0] z = scale z * (E (hh z) 18 10).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_10, GL_18_10, LL_18_10, C4_18_10, C2_18_10, C1_18_10, C0_18_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 11 = scale z * Er z 18 11 := by
  rw [Q_18_11]
  change B557.pev [0] z = scale z * (E (hh z) 18 11).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_11, GL_18_11, LL_18_11, C4_18_11, C2_18_11, C1_18_11, C0_18_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 12 = scale z * Er z 18 12 := by
  rw [Q_18_12]
  change B557.pev [0] z = scale z * (E (hh z) 18 12).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_12, GL_18_12, LL_18_12, C4_18_12, C2_18_12, C1_18_12, C0_18_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 13 = scale z * Er z 18 13 := by
  rw [Q_18_13]
  change B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z = scale z * (E (hh z) 18 13).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_13, GL_18_13, LL_18_13, C4_18_13, C2_18_13, C1_18_13, C0_18_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 14 = scale z * Er z 18 14 := by
  rw [Q_18_14]
  change B557.pev [0] z = scale z * (E (hh z) 18 14).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_14, GL_18_14, LL_18_14, C4_18_14, C2_18_14, C1_18_14, C0_18_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 15 = scale z * Er z 18 15 := by
  rw [Q_18_15]
  change B557.pev [0] z = scale z * (E (hh z) 18 15).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_15, GL_18_15, LL_18_15, C4_18_15, C2_18_15, C1_18_15, C0_18_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 16 = scale z * Er z 18 16 := by
  rw [Q_18_16]
  change B557.pev [0] z = scale z * (E (hh z) 18 16).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_16, GL_18_16, LL_18_16, C4_18_16, C2_18_16, C1_18_16, C0_18_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 17 = scale z * Er z 18 17 := by
  rw [Q_18_17]
  change B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z = scale z * (E (hh z) 18 17).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_17, GL_18_17, LL_18_17, C4_18_17, C2_18_17, C1_18_17, C0_18_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 18 = scale z * Er z 18 18 := by
  rw [Q_18_18]
  change B557.pev [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] z = scale z * (E (hh z) 18 18).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_18, GL_18_18, LL_18_18, C4_18_18, C2_18_18, C1_18_18, C0_18_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 19 = scale z * Er z 18 19 := by
  rw [Q_18_19]
  change B557.pev [0] z = scale z * (E (hh z) 18 19).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_19, GL_18_19, LL_18_19, C4_18_19, C2_18_19, C1_18_19, C0_18_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 20 = scale z * Er z 18 20 := by
  rw [Q_18_20]
  change B557.pev [0] z = scale z * (E (hh z) 18 20).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_20, GL_18_20, LL_18_20, C4_18_20, C2_18_20, C1_18_20, C0_18_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 21 = scale z * Er z 18 21 := by
  rw [Q_18_21]
  change B557.pev [0] z = scale z * (E (hh z) 18 21).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_21, GL_18_21, LL_18_21, C4_18_21, C2_18_21, C1_18_21, C0_18_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 22 = scale z * Er z 18 22 := by
  rw [Q_18_22]
  change B557.pev [0] z = scale z * (E (hh z) 18 22).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_22, GL_18_22, LL_18_22, C4_18_22, C2_18_22, C1_18_22, C0_18_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 23 = scale z * Er z 18 23 := by
  rw [Q_18_23]
  change B557.pev [0] z = scale z * (E (hh z) 18 23).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_23, GL_18_23, LL_18_23, C4_18_23, C2_18_23, C1_18_23, C0_18_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 24 = scale z * Er z 18 24 := by
  rw [Q_18_24]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * -(E (hh z) 18 0).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_0, L_18_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 25 = scale z * Er z 18 25 := by
  rw [Q_18_25]
  change B557.pev [0] z = scale z * -(E (hh z) 18 1).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_1, L_18_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 26 = scale z * Er z 18 26 := by
  rw [Q_18_26]
  change B557.pev [0] z = scale z * -(E (hh z) 18 2).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_2, L_18_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 27 = scale z * Er z 18 27 := by
  rw [Q_18_27]
  change B557.pev [0] z = scale z * -(E (hh z) 18 3).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_3, L_18_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 28 = scale z * Er z 18 28 := by
  rw [Q_18_28]
  change B557.pev [0] z = scale z * -(E (hh z) 18 4).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_4, L_18_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 29 = scale z * Er z 18 29 := by
  rw [Q_18_29]
  change B557.pev [0] z = scale z * -(E (hh z) 18 5).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_5, L_18_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 30 = scale z * Er z 18 30 := by
  rw [Q_18_30]
  change B557.pev [0] z = scale z * -(E (hh z) 18 6).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_6, L_18_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 31 = scale z * Er z 18 31 := by
  rw [Q_18_31]
  change B557.pev [0] z = scale z * -(E (hh z) 18 7).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_7, L_18_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 32 = scale z * Er z 18 32 := by
  rw [Q_18_32]
  change B557.pev [0] z = scale z * -(E (hh z) 18 8).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_8, L_18_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 33 = scale z * Er z 18 33 := by
  rw [Q_18_33]
  change B557.pev [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] z = scale z * -(E (hh z) 18 9).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_9, L_18_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 34 = scale z * Er z 18 34 := by
  rw [Q_18_34]
  change B557.pev [0] z = scale z * -(E (hh z) 18 10).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_10, L_18_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 35 = scale z * Er z 18 35 := by
  rw [Q_18_35]
  change B557.pev [0] z = scale z * -(E (hh z) 18 11).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_11, L_18_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 36 = scale z * Er z 18 36 := by
  rw [Q_18_36]
  change B557.pev [0] z = scale z * -(E (hh z) 18 12).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_12, L_18_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 37 = scale z * Er z 18 37 := by
  rw [Q_18_37]
  change B557.pev [0] z = scale z * -(E (hh z) 18 13).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_13, L_18_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 38 = scale z * Er z 18 38 := by
  rw [Q_18_38]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * -(E (hh z) 18 14).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_14, L_18_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 39 = scale z * Er z 18 39 := by
  rw [Q_18_39]
  change B557.pev [0] z = scale z * -(E (hh z) 18 15).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_15, L_18_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 40 = scale z * Er z 18 40 := by
  rw [Q_18_40]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * -(E (hh z) 18 16).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_16, L_18_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 41 = scale z * Er z 18 41 := by
  rw [Q_18_41]
  change B557.pev [0] z = scale z * -(E (hh z) 18 17).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_17, L_18_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 42 = scale z * Er z 18 42 := by
  rw [Q_18_42]
  change B557.pev [0] z = scale z * -(E (hh z) 18 18).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_18, L_18_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 43 = scale z * Er z 18 43 := by
  rw [Q_18_43]
  change B557.pev [0] z = scale z * -(E (hh z) 18 19).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_19, L_18_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 44 = scale z * Er z 18 44 := by
  rw [Q_18_44]
  change B557.pev [0] z = scale z * -(E (hh z) 18 20).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_20, L_18_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 45 = scale z * Er z 18 45 := by
  rw [Q_18_45]
  change B557.pev [0] z = scale z * -(E (hh z) 18 21).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_21, L_18_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 46 = scale z * Er z 18 46 := by
  rw [Q_18_46]
  change B557.pev [0] z = scale z * -(E (hh z) 18 22).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_22, L_18_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_18_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 18 47 = scale z * Er z 18 47 := by
  rw [Q_18_47]
  change B557.pev [0] z = scale z * -(E (hh z) 18 23).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_18_23, L_18_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 0 = scale z * Er z 19 0 := by
  rw [Q_19_0]
  change B557.pev [0] z = scale z * (E (hh z) 19 0).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_0, GL_19_0, LL_19_0, C4_19_0, C2_19_0, C1_19_0, C0_19_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 1 = scale z * Er z 19 1 := by
  rw [Q_19_1]
  change B557.pev [0] z = scale z * (E (hh z) 19 1).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_1, GL_19_1, LL_19_1, C4_19_1, C2_19_1, C1_19_1, C0_19_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 2 = scale z * Er z 19 2 := by
  rw [Q_19_2]
  change B557.pev [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] z = scale z * (E (hh z) 19 2).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_2, GL_19_2, LL_19_2, C4_19_2, C2_19_2, C1_19_2, C0_19_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 3 = scale z * Er z 19 3 := by
  rw [Q_19_3]
  change B557.pev [0] z = scale z * (E (hh z) 19 3).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_3, GL_19_3, LL_19_3, C4_19_3, C2_19_3, C1_19_3, C0_19_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 4 = scale z * Er z 19 4 := by
  rw [Q_19_4]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 19 4).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_4, GL_19_4, LL_19_4, C4_19_4, C2_19_4, C1_19_4, C0_19_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 5 = scale z * Er z 19 5 := by
  rw [Q_19_5]
  change B557.pev [0] z = scale z * (E (hh z) 19 5).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_5, GL_19_5, LL_19_5, C4_19_5, C2_19_5, C1_19_5, C0_19_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 6 = scale z * Er z 19 6 := by
  rw [Q_19_6]
  change B557.pev [0] z = scale z * (E (hh z) 19 6).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_6, GL_19_6, LL_19_6, C4_19_6, C2_19_6, C1_19_6, C0_19_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 7 = scale z * Er z 19 7 := by
  rw [Q_19_7]
  change B557.pev [0] z = scale z * (E (hh z) 19 7).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_7, GL_19_7, LL_19_7, C4_19_7, C2_19_7, C1_19_7, C0_19_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 8 = scale z * Er z 19 8 := by
  rw [Q_19_8]
  change B557.pev [0] z = scale z * (E (hh z) 19 8).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_8, GL_19_8, LL_19_8, C4_19_8, C2_19_8, C1_19_8, C0_19_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 9 = scale z * Er z 19 9 := by
  rw [Q_19_9]
  change B557.pev [0] z = scale z * (E (hh z) 19 9).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_9, GL_19_9, LL_19_9, C4_19_9, C2_19_9, C1_19_9, C0_19_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 10 = scale z * Er z 19 10 := by
  rw [Q_19_10]
  change B557.pev [0] z = scale z * (E (hh z) 19 10).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_10, GL_19_10, LL_19_10, C4_19_10, C2_19_10, C1_19_10, C0_19_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 11 = scale z * Er z 19 11 := by
  rw [Q_19_11]
  change B557.pev [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] z = scale z * (E (hh z) 19 11).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_11, GL_19_11, LL_19_11, C4_19_11, C2_19_11, C1_19_11, C0_19_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 12 = scale z * Er z 19 12 := by
  rw [Q_19_12]
  change B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z = scale z * (E (hh z) 19 12).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_12, GL_19_12, LL_19_12, C4_19_12, C2_19_12, C1_19_12, C0_19_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 13 = scale z * Er z 19 13 := by
  rw [Q_19_13]
  change B557.pev [0] z = scale z * (E (hh z) 19 13).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_13, GL_19_13, LL_19_13, C4_19_13, C2_19_13, C1_19_13, C0_19_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 14 = scale z * Er z 19 14 := by
  rw [Q_19_14]
  change B557.pev [0] z = scale z * (E (hh z) 19 14).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_14, GL_19_14, LL_19_14, C4_19_14, C2_19_14, C1_19_14, C0_19_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 15 = scale z * Er z 19 15 := by
  rw [Q_19_15]
  change B557.pev [0] z = scale z * (E (hh z) 19 15).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_15, GL_19_15, LL_19_15, C4_19_15, C2_19_15, C1_19_15, C0_19_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 16 = scale z * Er z 19 16 := by
  rw [Q_19_16]
  change B557.pev [0] z = scale z * (E (hh z) 19 16).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_16, GL_19_16, LL_19_16, C4_19_16, C2_19_16, C1_19_16, C0_19_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 17 = scale z * Er z 19 17 := by
  rw [Q_19_17]
  change B557.pev [0] z = scale z * (E (hh z) 19 17).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_17, GL_19_17, LL_19_17, C4_19_17, C2_19_17, C1_19_17, C0_19_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 18 = scale z * Er z 19 18 := by
  rw [Q_19_18]
  change B557.pev [0] z = scale z * (E (hh z) 19 18).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_18, GL_19_18, LL_19_18, C4_19_18, C2_19_18, C1_19_18, C0_19_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 19 = scale z * Er z 19 19 := by
  rw [Q_19_19]
  change B557.pev [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] z = scale z * (E (hh z) 19 19).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_19, GL_19_19, LL_19_19, C4_19_19, C2_19_19, C1_19_19, C0_19_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 20 = scale z * Er z 19 20 := by
  rw [Q_19_20]
  change B557.pev [0] z = scale z * (E (hh z) 19 20).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_20, GL_19_20, LL_19_20, C4_19_20, C2_19_20, C1_19_20, C0_19_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 21 = scale z * Er z 19 21 := by
  rw [Q_19_21]
  change B557.pev [0] z = scale z * (E (hh z) 19 21).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_21, GL_19_21, LL_19_21, C4_19_21, C2_19_21, C1_19_21, C0_19_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 22 = scale z * Er z 19 22 := by
  rw [Q_19_22]
  change B557.pev [0] z = scale z * (E (hh z) 19 22).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_22, GL_19_22, LL_19_22, C4_19_22, C2_19_22, C1_19_22, C0_19_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 23 = scale z * Er z 19 23 := by
  rw [Q_19_23]
  change B557.pev [0] z = scale z * (E (hh z) 19 23).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_23, GL_19_23, LL_19_23, C4_19_23, C2_19_23, C1_19_23, C0_19_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 24 = scale z * Er z 19 24 := by
  rw [Q_19_24]
  change B557.pev [0] z = scale z * -(E (hh z) 19 0).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_0, L_19_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 25 = scale z * Er z 19 25 := by
  rw [Q_19_25]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * -(E (hh z) 19 1).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_1, L_19_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 26 = scale z * Er z 19 26 := by
  rw [Q_19_26]
  change B557.pev [0] z = scale z * -(E (hh z) 19 2).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_2, L_19_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 27 = scale z * Er z 19 27 := by
  rw [Q_19_27]
  change B557.pev [0] z = scale z * -(E (hh z) 19 3).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_3, L_19_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 28 = scale z * Er z 19 28 := by
  rw [Q_19_28]
  change B557.pev [0] z = scale z * -(E (hh z) 19 4).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_4, L_19_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 29 = scale z * Er z 19 29 := by
  rw [Q_19_29]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * -(E (hh z) 19 5).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_5, L_19_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 30 = scale z * Er z 19 30 := by
  rw [Q_19_30]
  change B557.pev [0] z = scale z * -(E (hh z) 19 6).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_6, L_19_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 31 = scale z * Er z 19 31 := by
  rw [Q_19_31]
  change B557.pev [0] z = scale z * -(E (hh z) 19 7).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_7, L_19_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 32 = scale z * Er z 19 32 := by
  rw [Q_19_32]
  change B557.pev [0] z = scale z * -(E (hh z) 19 8).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_8, L_19_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 33 = scale z * Er z 19 33 := by
  rw [Q_19_33]
  change B557.pev [0] z = scale z * -(E (hh z) 19 9).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_9, L_19_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 34 = scale z * Er z 19 34 := by
  rw [Q_19_34]
  change B557.pev [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] z = scale z * -(E (hh z) 19 10).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_10, L_19_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 35 = scale z * Er z 19 35 := by
  rw [Q_19_35]
  change B557.pev [0] z = scale z * -(E (hh z) 19 11).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_11, L_19_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 36 = scale z * Er z 19 36 := by
  rw [Q_19_36]
  change B557.pev [0] z = scale z * -(E (hh z) 19 12).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_12, L_19_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 37 = scale z * Er z 19 37 := by
  rw [Q_19_37]
  change B557.pev [0] z = scale z * -(E (hh z) 19 13).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_13, L_19_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 38 = scale z * Er z 19 38 := by
  rw [Q_19_38]
  change B557.pev [0] z = scale z * -(E (hh z) 19 14).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_14, L_19_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 39 = scale z * Er z 19 39 := by
  rw [Q_19_39]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * -(E (hh z) 19 15).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_15, L_19_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 40 = scale z * Er z 19 40 := by
  rw [Q_19_40]
  change B557.pev [0] z = scale z * -(E (hh z) 19 16).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_16, L_19_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 41 = scale z * Er z 19 41 := by
  rw [Q_19_41]
  change B557.pev [0] z = scale z * -(E (hh z) 19 17).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_17, L_19_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 42 = scale z * Er z 19 42 := by
  rw [Q_19_42]
  change B557.pev [0] z = scale z * -(E (hh z) 19 18).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_18, L_19_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 43 = scale z * Er z 19 43 := by
  rw [Q_19_43]
  change B557.pev [0] z = scale z * -(E (hh z) 19 19).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_19, L_19_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 44 = scale z * Er z 19 44 := by
  rw [Q_19_44]
  change B557.pev [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] z = scale z * -(E (hh z) 19 20).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_20, L_19_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 45 = scale z * Er z 19 45 := by
  rw [Q_19_45]
  change B557.pev [0] z = scale z * -(E (hh z) 19 21).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_21, L_19_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 46 = scale z * Er z 19 46 := by
  rw [Q_19_46]
  change B557.pev [0] z = scale z * -(E (hh z) 19 22).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_22, L_19_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_19_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 19 47 = scale z * Er z 19 47 := by
  rw [Q_19_47]
  change B557.pev [0] z = scale z * -(E (hh z) 19 23).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_19_23, L_19_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 0 = scale z * Er z 42 0 := by
  rw [Q_42_0]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 18 0).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_0, L_18_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 1 = scale z * Er z 42 1 := by
  rw [Q_42_1]
  change B557.pev [0] z = scale z * (E (hh z) 18 1).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_1, L_18_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 2 = scale z * Er z 42 2 := by
  rw [Q_42_2]
  change B557.pev [0] z = scale z * (E (hh z) 18 2).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_2, L_18_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 3 = scale z * Er z 42 3 := by
  rw [Q_42_3]
  change B557.pev [0] z = scale z * (E (hh z) 18 3).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_3, L_18_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 4 = scale z * Er z 42 4 := by
  rw [Q_42_4]
  change B557.pev [0] z = scale z * (E (hh z) 18 4).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_4, L_18_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 5 = scale z * Er z 42 5 := by
  rw [Q_42_5]
  change B557.pev [0] z = scale z * (E (hh z) 18 5).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_5, L_18_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 6 = scale z * Er z 42 6 := by
  rw [Q_42_6]
  change B557.pev [0] z = scale z * (E (hh z) 18 6).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_6, L_18_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 7 = scale z * Er z 42 7 := by
  rw [Q_42_7]
  change B557.pev [0] z = scale z * (E (hh z) 18 7).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_7, L_18_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 8 = scale z * Er z 42 8 := by
  rw [Q_42_8]
  change B557.pev [0] z = scale z * (E (hh z) 18 8).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_8, L_18_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 9 = scale z * Er z 42 9 := by
  rw [Q_42_9]
  change B557.pev [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] z = scale z * (E (hh z) 18 9).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_9, L_18_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 10 = scale z * Er z 42 10 := by
  rw [Q_42_10]
  change B557.pev [0] z = scale z * (E (hh z) 18 10).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_10, L_18_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 11 = scale z * Er z 42 11 := by
  rw [Q_42_11]
  change B557.pev [0] z = scale z * (E (hh z) 18 11).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_11, L_18_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 12 = scale z * Er z 42 12 := by
  rw [Q_42_12]
  change B557.pev [0] z = scale z * (E (hh z) 18 12).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_12, L_18_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 13 = scale z * Er z 42 13 := by
  rw [Q_42_13]
  change B557.pev [0] z = scale z * (E (hh z) 18 13).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_13, L_18_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 14 = scale z * Er z 42 14 := by
  rw [Q_42_14]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 18 14).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_14, L_18_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 15 = scale z * Er z 42 15 := by
  rw [Q_42_15]
  change B557.pev [0] z = scale z * (E (hh z) 18 15).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_15, L_18_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 16 = scale z * Er z 42 16 := by
  rw [Q_42_16]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 18 16).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_16, L_18_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 17 = scale z * Er z 42 17 := by
  rw [Q_42_17]
  change B557.pev [0] z = scale z * (E (hh z) 18 17).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_17, L_18_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 18 = scale z * Er z 42 18 := by
  rw [Q_42_18]
  change B557.pev [0] z = scale z * (E (hh z) 18 18).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_18, L_18_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 19 = scale z * Er z 42 19 := by
  rw [Q_42_19]
  change B557.pev [0] z = scale z * (E (hh z) 18 19).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_19, L_18_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 20 = scale z * Er z 42 20 := by
  rw [Q_42_20]
  change B557.pev [0] z = scale z * (E (hh z) 18 20).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_20, L_18_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 21 = scale z * Er z 42 21 := by
  rw [Q_42_21]
  change B557.pev [0] z = scale z * (E (hh z) 18 21).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_21, L_18_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 22 = scale z * Er z 42 22 := by
  rw [Q_42_22]
  change B557.pev [0] z = scale z * (E (hh z) 18 22).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_22, L_18_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 23 = scale z * Er z 42 23 := by
  rw [Q_42_23]
  change B557.pev [0] z = scale z * (E (hh z) 18 23).im
  rw [cleared_im z hz0 hz1]
  rw [G_18_23, L_18_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 24 = scale z * Er z 42 24 := by
  rw [Q_42_24]
  change B557.pev [0] z = scale z * (E (hh z) 18 0).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_0, GL_18_0, LL_18_0, C4_18_0, C2_18_0, C1_18_0, C0_18_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 25 = scale z * Er z 42 25 := by
  rw [Q_42_25]
  change B557.pev [0] z = scale z * (E (hh z) 18 1).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_1, GL_18_1, LL_18_1, C4_18_1, C2_18_1, C1_18_1, C0_18_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 26 = scale z * Er z 42 26 := by
  rw [Q_42_26]
  change B557.pev [0] z = scale z * (E (hh z) 18 2).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_2, GL_18_2, LL_18_2, C4_18_2, C2_18_2, C1_18_2, C0_18_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 27 = scale z * Er z 42 27 := by
  rw [Q_42_27]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 18 3).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_3, GL_18_3, LL_18_3, C4_18_3, C2_18_3, C1_18_3, C0_18_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 28 = scale z * Er z 42 28 := by
  rw [Q_42_28]
  change B557.pev [0] z = scale z * (E (hh z) 18 4).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_4, GL_18_4, LL_18_4, C4_18_4, C2_18_4, C1_18_4, C0_18_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 29 = scale z * Er z 42 29 := by
  rw [Q_42_29]
  change B557.pev [0] z = scale z * (E (hh z) 18 5).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_5, GL_18_5, LL_18_5, C4_18_5, C2_18_5, C1_18_5, C0_18_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 30 = scale z * Er z 42 30 := by
  rw [Q_42_30]
  change B557.pev [0] z = scale z * (E (hh z) 18 6).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_6, GL_18_6, LL_18_6, C4_18_6, C2_18_6, C1_18_6, C0_18_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 31 = scale z * Er z 42 31 := by
  rw [Q_42_31]
  change B557.pev [0] z = scale z * (E (hh z) 18 7).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_7, GL_18_7, LL_18_7, C4_18_7, C2_18_7, C1_18_7, C0_18_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 32 = scale z * Er z 42 32 := by
  rw [Q_42_32]
  change B557.pev [0] z = scale z * (E (hh z) 18 8).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_8, GL_18_8, LL_18_8, C4_18_8, C2_18_8, C1_18_8, C0_18_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 33 = scale z * Er z 42 33 := by
  rw [Q_42_33]
  change B557.pev [0] z = scale z * (E (hh z) 18 9).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_9, GL_18_9, LL_18_9, C4_18_9, C2_18_9, C1_18_9, C0_18_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 34 = scale z * Er z 42 34 := by
  rw [Q_42_34]
  change B557.pev [0] z = scale z * (E (hh z) 18 10).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_10, GL_18_10, LL_18_10, C4_18_10, C2_18_10, C1_18_10, C0_18_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 35 = scale z * Er z 42 35 := by
  rw [Q_42_35]
  change B557.pev [0] z = scale z * (E (hh z) 18 11).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_11, GL_18_11, LL_18_11, C4_18_11, C2_18_11, C1_18_11, C0_18_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 36 = scale z * Er z 42 36 := by
  rw [Q_42_36]
  change B557.pev [0] z = scale z * (E (hh z) 18 12).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_12, GL_18_12, LL_18_12, C4_18_12, C2_18_12, C1_18_12, C0_18_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 37 = scale z * Er z 42 37 := by
  rw [Q_42_37]
  change B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z = scale z * (E (hh z) 18 13).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_13, GL_18_13, LL_18_13, C4_18_13, C2_18_13, C1_18_13, C0_18_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 38 = scale z * Er z 42 38 := by
  rw [Q_42_38]
  change B557.pev [0] z = scale z * (E (hh z) 18 14).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_14, GL_18_14, LL_18_14, C4_18_14, C2_18_14, C1_18_14, C0_18_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 39 = scale z * Er z 42 39 := by
  rw [Q_42_39]
  change B557.pev [0] z = scale z * (E (hh z) 18 15).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_15, GL_18_15, LL_18_15, C4_18_15, C2_18_15, C1_18_15, C0_18_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 40 = scale z * Er z 42 40 := by
  rw [Q_42_40]
  change B557.pev [0] z = scale z * (E (hh z) 18 16).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_16, GL_18_16, LL_18_16, C4_18_16, C2_18_16, C1_18_16, C0_18_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 41 = scale z * Er z 42 41 := by
  rw [Q_42_41]
  change B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z = scale z * (E (hh z) 18 17).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_17, GL_18_17, LL_18_17, C4_18_17, C2_18_17, C1_18_17, C0_18_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 42 = scale z * Er z 42 42 := by
  rw [Q_42_42]
  change B557.pev [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] z = scale z * (E (hh z) 18 18).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_18, GL_18_18, LL_18_18, C4_18_18, C2_18_18, C1_18_18, C0_18_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 43 = scale z * Er z 42 43 := by
  rw [Q_42_43]
  change B557.pev [0] z = scale z * (E (hh z) 18 19).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_19, GL_18_19, LL_18_19, C4_18_19, C2_18_19, C1_18_19, C0_18_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 44 = scale z * Er z 42 44 := by
  rw [Q_42_44]
  change B557.pev [0] z = scale z * (E (hh z) 18 20).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_20, GL_18_20, LL_18_20, C4_18_20, C2_18_20, C1_18_20, C0_18_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 45 = scale z * Er z 42 45 := by
  rw [Q_42_45]
  change B557.pev [0] z = scale z * (E (hh z) 18 21).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_21, GL_18_21, LL_18_21, C4_18_21, C2_18_21, C1_18_21, C0_18_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 46 = scale z * Er z 42 46 := by
  rw [Q_42_46]
  change B557.pev [0] z = scale z * (E (hh z) 18 22).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_22, GL_18_22, LL_18_22, C4_18_22, C2_18_22, C1_18_22, C0_18_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_42_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 42 47 = scale z * Er z 42 47 := by
  rw [Q_42_47]
  change B557.pev [0] z = scale z * (E (hh z) 18 23).re
  rw [cleared_re z hz0 hz1]
  rw [GG_18_23, GL_18_23, LL_18_23, C4_18_23, C2_18_23, C1_18_23, C0_18_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 0 = scale z * Er z 43 0 := by
  rw [Q_43_0]
  change B557.pev [0] z = scale z * (E (hh z) 19 0).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_0, L_19_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 1 = scale z * Er z 43 1 := by
  rw [Q_43_1]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 19 1).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_1, L_19_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 2 = scale z * Er z 43 2 := by
  rw [Q_43_2]
  change B557.pev [0] z = scale z * (E (hh z) 19 2).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_2, L_19_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 3 = scale z * Er z 43 3 := by
  rw [Q_43_3]
  change B557.pev [0] z = scale z * (E (hh z) 19 3).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_3, L_19_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 4 = scale z * Er z 43 4 := by
  rw [Q_43_4]
  change B557.pev [0] z = scale z * (E (hh z) 19 4).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_4, L_19_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 5 = scale z * Er z 43 5 := by
  rw [Q_43_5]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 19 5).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_5, L_19_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 6 = scale z * Er z 43 6 := by
  rw [Q_43_6]
  change B557.pev [0] z = scale z * (E (hh z) 19 6).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_6, L_19_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 7 = scale z * Er z 43 7 := by
  rw [Q_43_7]
  change B557.pev [0] z = scale z * (E (hh z) 19 7).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_7, L_19_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 8 = scale z * Er z 43 8 := by
  rw [Q_43_8]
  change B557.pev [0] z = scale z * (E (hh z) 19 8).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_8, L_19_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 9 = scale z * Er z 43 9 := by
  rw [Q_43_9]
  change B557.pev [0] z = scale z * (E (hh z) 19 9).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_9, L_19_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 10 = scale z * Er z 43 10 := by
  rw [Q_43_10]
  change B557.pev [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] z = scale z * (E (hh z) 19 10).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_10, L_19_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 11 = scale z * Er z 43 11 := by
  rw [Q_43_11]
  change B557.pev [0] z = scale z * (E (hh z) 19 11).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_11, L_19_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 12 = scale z * Er z 43 12 := by
  rw [Q_43_12]
  change B557.pev [0] z = scale z * (E (hh z) 19 12).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_12, L_19_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 13 = scale z * Er z 43 13 := by
  rw [Q_43_13]
  change B557.pev [0] z = scale z * (E (hh z) 19 13).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_13, L_19_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 14 = scale z * Er z 43 14 := by
  rw [Q_43_14]
  change B557.pev [0] z = scale z * (E (hh z) 19 14).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_14, L_19_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 15 = scale z * Er z 43 15 := by
  rw [Q_43_15]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 19 15).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_15, L_19_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 16 = scale z * Er z 43 16 := by
  rw [Q_43_16]
  change B557.pev [0] z = scale z * (E (hh z) 19 16).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_16, L_19_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 17 = scale z * Er z 43 17 := by
  rw [Q_43_17]
  change B557.pev [0] z = scale z * (E (hh z) 19 17).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_17, L_19_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 18 = scale z * Er z 43 18 := by
  rw [Q_43_18]
  change B557.pev [0] z = scale z * (E (hh z) 19 18).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_18, L_19_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 19 = scale z * Er z 43 19 := by
  rw [Q_43_19]
  change B557.pev [0] z = scale z * (E (hh z) 19 19).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_19, L_19_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 20 = scale z * Er z 43 20 := by
  rw [Q_43_20]
  change B557.pev [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] z = scale z * (E (hh z) 19 20).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_20, L_19_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 21 = scale z * Er z 43 21 := by
  rw [Q_43_21]
  change B557.pev [0] z = scale z * (E (hh z) 19 21).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_21, L_19_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 22 = scale z * Er z 43 22 := by
  rw [Q_43_22]
  change B557.pev [0] z = scale z * (E (hh z) 19 22).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_22, L_19_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 23 = scale z * Er z 43 23 := by
  rw [Q_43_23]
  change B557.pev [0] z = scale z * (E (hh z) 19 23).im
  rw [cleared_im z hz0 hz1]
  rw [G_19_23, L_19_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 24 = scale z * Er z 43 24 := by
  rw [Q_43_24]
  change B557.pev [0] z = scale z * (E (hh z) 19 0).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_0, GL_19_0, LL_19_0, C4_19_0, C2_19_0, C1_19_0, C0_19_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 25 = scale z * Er z 43 25 := by
  rw [Q_43_25]
  change B557.pev [0] z = scale z * (E (hh z) 19 1).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_1, GL_19_1, LL_19_1, C4_19_1, C2_19_1, C1_19_1, C0_19_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 26 = scale z * Er z 43 26 := by
  rw [Q_43_26]
  change B557.pev [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] z = scale z * (E (hh z) 19 2).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_2, GL_19_2, LL_19_2, C4_19_2, C2_19_2, C1_19_2, C0_19_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 27 = scale z * Er z 43 27 := by
  rw [Q_43_27]
  change B557.pev [0] z = scale z * (E (hh z) 19 3).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_3, GL_19_3, LL_19_3, C4_19_3, C2_19_3, C1_19_3, C0_19_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 28 = scale z * Er z 43 28 := by
  rw [Q_43_28]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 19 4).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_4, GL_19_4, LL_19_4, C4_19_4, C2_19_4, C1_19_4, C0_19_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 29 = scale z * Er z 43 29 := by
  rw [Q_43_29]
  change B557.pev [0] z = scale z * (E (hh z) 19 5).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_5, GL_19_5, LL_19_5, C4_19_5, C2_19_5, C1_19_5, C0_19_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 30 = scale z * Er z 43 30 := by
  rw [Q_43_30]
  change B557.pev [0] z = scale z * (E (hh z) 19 6).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_6, GL_19_6, LL_19_6, C4_19_6, C2_19_6, C1_19_6, C0_19_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 31 = scale z * Er z 43 31 := by
  rw [Q_43_31]
  change B557.pev [0] z = scale z * (E (hh z) 19 7).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_7, GL_19_7, LL_19_7, C4_19_7, C2_19_7, C1_19_7, C0_19_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 32 = scale z * Er z 43 32 := by
  rw [Q_43_32]
  change B557.pev [0] z = scale z * (E (hh z) 19 8).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_8, GL_19_8, LL_19_8, C4_19_8, C2_19_8, C1_19_8, C0_19_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 33 = scale z * Er z 43 33 := by
  rw [Q_43_33]
  change B557.pev [0] z = scale z * (E (hh z) 19 9).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_9, GL_19_9, LL_19_9, C4_19_9, C2_19_9, C1_19_9, C0_19_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 34 = scale z * Er z 43 34 := by
  rw [Q_43_34]
  change B557.pev [0] z = scale z * (E (hh z) 19 10).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_10, GL_19_10, LL_19_10, C4_19_10, C2_19_10, C1_19_10, C0_19_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 35 = scale z * Er z 43 35 := by
  rw [Q_43_35]
  change B557.pev [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] z = scale z * (E (hh z) 19 11).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_11, GL_19_11, LL_19_11, C4_19_11, C2_19_11, C1_19_11, C0_19_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 36 = scale z * Er z 43 36 := by
  rw [Q_43_36]
  change B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z = scale z * (E (hh z) 19 12).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_12, GL_19_12, LL_19_12, C4_19_12, C2_19_12, C1_19_12, C0_19_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 37 = scale z * Er z 43 37 := by
  rw [Q_43_37]
  change B557.pev [0] z = scale z * (E (hh z) 19 13).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_13, GL_19_13, LL_19_13, C4_19_13, C2_19_13, C1_19_13, C0_19_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 38 = scale z * Er z 43 38 := by
  rw [Q_43_38]
  change B557.pev [0] z = scale z * (E (hh z) 19 14).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_14, GL_19_14, LL_19_14, C4_19_14, C2_19_14, C1_19_14, C0_19_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 39 = scale z * Er z 43 39 := by
  rw [Q_43_39]
  change B557.pev [0] z = scale z * (E (hh z) 19 15).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_15, GL_19_15, LL_19_15, C4_19_15, C2_19_15, C1_19_15, C0_19_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 40 = scale z * Er z 43 40 := by
  rw [Q_43_40]
  change B557.pev [0] z = scale z * (E (hh z) 19 16).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_16, GL_19_16, LL_19_16, C4_19_16, C2_19_16, C1_19_16, C0_19_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 41 = scale z * Er z 43 41 := by
  rw [Q_43_41]
  change B557.pev [0] z = scale z * (E (hh z) 19 17).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_17, GL_19_17, LL_19_17, C4_19_17, C2_19_17, C1_19_17, C0_19_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 42 = scale z * Er z 43 42 := by
  rw [Q_43_42]
  change B557.pev [0] z = scale z * (E (hh z) 19 18).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_18, GL_19_18, LL_19_18, C4_19_18, C2_19_18, C1_19_18, C0_19_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 43 = scale z * Er z 43 43 := by
  rw [Q_43_43]
  change B557.pev [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] z = scale z * (E (hh z) 19 19).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_19, GL_19_19, LL_19_19, C4_19_19, C2_19_19, C1_19_19, C0_19_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 44 = scale z * Er z 43 44 := by
  rw [Q_43_44]
  change B557.pev [0] z = scale z * (E (hh z) 19 20).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_20, GL_19_20, LL_19_20, C4_19_20, C2_19_20, C1_19_20, C0_19_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 45 = scale z * Er z 43 45 := by
  rw [Q_43_45]
  change B557.pev [0] z = scale z * (E (hh z) 19 21).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_21, GL_19_21, LL_19_21, C4_19_21, C2_19_21, C1_19_21, C0_19_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 46 = scale z * Er z 43 46 := by
  rw [Q_43_46]
  change B557.pev [0] z = scale z * (E (hh z) 19 22).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_22, GL_19_22, LL_19_22, C4_19_22, C2_19_22, C1_19_22, C0_19_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_43_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 43 47 = scale z * Er z 43 47 := by
  rw [Q_43_47]
  change B557.pev [0] z = scale z * (E (hh z) 19 23).re
  rw [cleared_re z hz0 hz1]
  rw [GG_19_23, GL_19_23, LL_19_23, C4_19_23, C2_19_23, C1_19_23, C0_19_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem assembled_row_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin 48) (hi : i.val = 18 ∨ i.val = 42) : Q z i j = scale z * Er z i j := by
  rcases hi with hi | hi
  · have ei : i = 18 := Fin.ext (by simpa using hi)
    subst i
    fin_cases j
    · exact entry_18_0 z hz0 hz1
    · exact entry_18_1 z hz0 hz1
    · exact entry_18_2 z hz0 hz1
    · exact entry_18_3 z hz0 hz1
    · exact entry_18_4 z hz0 hz1
    · exact entry_18_5 z hz0 hz1
    · exact entry_18_6 z hz0 hz1
    · exact entry_18_7 z hz0 hz1
    · exact entry_18_8 z hz0 hz1
    · exact entry_18_9 z hz0 hz1
    · exact entry_18_10 z hz0 hz1
    · exact entry_18_11 z hz0 hz1
    · exact entry_18_12 z hz0 hz1
    · exact entry_18_13 z hz0 hz1
    · exact entry_18_14 z hz0 hz1
    · exact entry_18_15 z hz0 hz1
    · exact entry_18_16 z hz0 hz1
    · exact entry_18_17 z hz0 hz1
    · exact entry_18_18 z hz0 hz1
    · exact entry_18_19 z hz0 hz1
    · exact entry_18_20 z hz0 hz1
    · exact entry_18_21 z hz0 hz1
    · exact entry_18_22 z hz0 hz1
    · exact entry_18_23 z hz0 hz1
    · exact entry_18_24 z hz0 hz1
    · exact entry_18_25 z hz0 hz1
    · exact entry_18_26 z hz0 hz1
    · exact entry_18_27 z hz0 hz1
    · exact entry_18_28 z hz0 hz1
    · exact entry_18_29 z hz0 hz1
    · exact entry_18_30 z hz0 hz1
    · exact entry_18_31 z hz0 hz1
    · exact entry_18_32 z hz0 hz1
    · exact entry_18_33 z hz0 hz1
    · exact entry_18_34 z hz0 hz1
    · exact entry_18_35 z hz0 hz1
    · exact entry_18_36 z hz0 hz1
    · exact entry_18_37 z hz0 hz1
    · exact entry_18_38 z hz0 hz1
    · exact entry_18_39 z hz0 hz1
    · exact entry_18_40 z hz0 hz1
    · exact entry_18_41 z hz0 hz1
    · exact entry_18_42 z hz0 hz1
    · exact entry_18_43 z hz0 hz1
    · exact entry_18_44 z hz0 hz1
    · exact entry_18_45 z hz0 hz1
    · exact entry_18_46 z hz0 hz1
    · exact entry_18_47 z hz0 hz1
  · have ei : i = 42 := Fin.ext (by simpa using hi)
    subst i
    fin_cases j
    · exact entry_42_0 z hz0 hz1
    · exact entry_42_1 z hz0 hz1
    · exact entry_42_2 z hz0 hz1
    · exact entry_42_3 z hz0 hz1
    · exact entry_42_4 z hz0 hz1
    · exact entry_42_5 z hz0 hz1
    · exact entry_42_6 z hz0 hz1
    · exact entry_42_7 z hz0 hz1
    · exact entry_42_8 z hz0 hz1
    · exact entry_42_9 z hz0 hz1
    · exact entry_42_10 z hz0 hz1
    · exact entry_42_11 z hz0 hz1
    · exact entry_42_12 z hz0 hz1
    · exact entry_42_13 z hz0 hz1
    · exact entry_42_14 z hz0 hz1
    · exact entry_42_15 z hz0 hz1
    · exact entry_42_16 z hz0 hz1
    · exact entry_42_17 z hz0 hz1
    · exact entry_42_18 z hz0 hz1
    · exact entry_42_19 z hz0 hz1
    · exact entry_42_20 z hz0 hz1
    · exact entry_42_21 z hz0 hz1
    · exact entry_42_22 z hz0 hz1
    · exact entry_42_23 z hz0 hz1
    · exact entry_42_24 z hz0 hz1
    · exact entry_42_25 z hz0 hz1
    · exact entry_42_26 z hz0 hz1
    · exact entry_42_27 z hz0 hz1
    · exact entry_42_28 z hz0 hz1
    · exact entry_42_29 z hz0 hz1
    · exact entry_42_30 z hz0 hz1
    · exact entry_42_31 z hz0 hz1
    · exact entry_42_32 z hz0 hz1
    · exact entry_42_33 z hz0 hz1
    · exact entry_42_34 z hz0 hz1
    · exact entry_42_35 z hz0 hz1
    · exact entry_42_36 z hz0 hz1
    · exact entry_42_37 z hz0 hz1
    · exact entry_42_38 z hz0 hz1
    · exact entry_42_39 z hz0 hz1
    · exact entry_42_40 z hz0 hz1
    · exact entry_42_41 z hz0 hz1
    · exact entry_42_42 z hz0 hz1
    · exact entry_42_43 z hz0 hz1
    · exact entry_42_44 z hz0 hz1
    · exact entry_42_45 z hz0 hz1
    · exact entry_42_46 z hz0 hz1
    · exact entry_42_47 z hz0 hz1
theorem assembled_row_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin 48) (hi : i.val = 19 ∨ i.val = 43) : Q z i j = scale z * Er z i j := by
  rcases hi with hi | hi
  · have ei : i = 19 := Fin.ext (by simpa using hi)
    subst i
    fin_cases j
    · exact entry_19_0 z hz0 hz1
    · exact entry_19_1 z hz0 hz1
    · exact entry_19_2 z hz0 hz1
    · exact entry_19_3 z hz0 hz1
    · exact entry_19_4 z hz0 hz1
    · exact entry_19_5 z hz0 hz1
    · exact entry_19_6 z hz0 hz1
    · exact entry_19_7 z hz0 hz1
    · exact entry_19_8 z hz0 hz1
    · exact entry_19_9 z hz0 hz1
    · exact entry_19_10 z hz0 hz1
    · exact entry_19_11 z hz0 hz1
    · exact entry_19_12 z hz0 hz1
    · exact entry_19_13 z hz0 hz1
    · exact entry_19_14 z hz0 hz1
    · exact entry_19_15 z hz0 hz1
    · exact entry_19_16 z hz0 hz1
    · exact entry_19_17 z hz0 hz1
    · exact entry_19_18 z hz0 hz1
    · exact entry_19_19 z hz0 hz1
    · exact entry_19_20 z hz0 hz1
    · exact entry_19_21 z hz0 hz1
    · exact entry_19_22 z hz0 hz1
    · exact entry_19_23 z hz0 hz1
    · exact entry_19_24 z hz0 hz1
    · exact entry_19_25 z hz0 hz1
    · exact entry_19_26 z hz0 hz1
    · exact entry_19_27 z hz0 hz1
    · exact entry_19_28 z hz0 hz1
    · exact entry_19_29 z hz0 hz1
    · exact entry_19_30 z hz0 hz1
    · exact entry_19_31 z hz0 hz1
    · exact entry_19_32 z hz0 hz1
    · exact entry_19_33 z hz0 hz1
    · exact entry_19_34 z hz0 hz1
    · exact entry_19_35 z hz0 hz1
    · exact entry_19_36 z hz0 hz1
    · exact entry_19_37 z hz0 hz1
    · exact entry_19_38 z hz0 hz1
    · exact entry_19_39 z hz0 hz1
    · exact entry_19_40 z hz0 hz1
    · exact entry_19_41 z hz0 hz1
    · exact entry_19_42 z hz0 hz1
    · exact entry_19_43 z hz0 hz1
    · exact entry_19_44 z hz0 hz1
    · exact entry_19_45 z hz0 hz1
    · exact entry_19_46 z hz0 hz1
    · exact entry_19_47 z hz0 hz1
  · have ei : i = 43 := Fin.ext (by simpa using hi)
    subst i
    fin_cases j
    · exact entry_43_0 z hz0 hz1
    · exact entry_43_1 z hz0 hz1
    · exact entry_43_2 z hz0 hz1
    · exact entry_43_3 z hz0 hz1
    · exact entry_43_4 z hz0 hz1
    · exact entry_43_5 z hz0 hz1
    · exact entry_43_6 z hz0 hz1
    · exact entry_43_7 z hz0 hz1
    · exact entry_43_8 z hz0 hz1
    · exact entry_43_9 z hz0 hz1
    · exact entry_43_10 z hz0 hz1
    · exact entry_43_11 z hz0 hz1
    · exact entry_43_12 z hz0 hz1
    · exact entry_43_13 z hz0 hz1
    · exact entry_43_14 z hz0 hz1
    · exact entry_43_15 z hz0 hz1
    · exact entry_43_16 z hz0 hz1
    · exact entry_43_17 z hz0 hz1
    · exact entry_43_18 z hz0 hz1
    · exact entry_43_19 z hz0 hz1
    · exact entry_43_20 z hz0 hz1
    · exact entry_43_21 z hz0 hz1
    · exact entry_43_22 z hz0 hz1
    · exact entry_43_23 z hz0 hz1
    · exact entry_43_24 z hz0 hz1
    · exact entry_43_25 z hz0 hz1
    · exact entry_43_26 z hz0 hz1
    · exact entry_43_27 z hz0 hz1
    · exact entry_43_28 z hz0 hz1
    · exact entry_43_29 z hz0 hz1
    · exact entry_43_30 z hz0 hz1
    · exact entry_43_31 z hz0 hz1
    · exact entry_43_32 z hz0 hz1
    · exact entry_43_33 z hz0 hz1
    · exact entry_43_34 z hz0 hz1
    · exact entry_43_35 z hz0 hz1
    · exact entry_43_36 z hz0 hz1
    · exact entry_43_37 z hz0 hz1
    · exact entry_43_38 z hz0 hz1
    · exact entry_43_39 z hz0 hz1
    · exact entry_43_40 z hz0 hz1
    · exact entry_43_41 z hz0 hz1
    · exact entry_43_42 z hz0 hz1
    · exact entry_43_43 z hz0 hz1
    · exact entry_43_44 z hz0 hz1
    · exact entry_43_45 z hz0 hz1
    · exact entry_43_46 z hz0 hz1
    · exact entry_43_47 z hz0 hz1
theorem literal_low074_mode_3_row_18
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 18 ∨ i.val = 42) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let tab : Fin 8 → B557.Raw3 := ![B074.Q_n3g0, B074.Q_n3g1, B074.Q_n3g2, B074.Q_n3g3, B074.Q_n3g4, B074.Q_n3g5, B074.Q_n3g6, B074.Q_n3g7];
    let Q : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z
      else 0;
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let Fn : Matrix (Fin 24) (Fin 24) ℂ :=
      (Complex.I * (3 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let Mn : Matrix (Fin 24) (Fin 24) ℂ :=
      (3 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
        Complex.I • CPhysOutputHermitianSymmetries134.lift G;
    let E : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) • (Fn.conjTranspose * Fn) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 +
      (2 : ℂ) • Mn - ((h ^ 2 / p h : ℝ) : ℂ) • (Mn * Mn);
    let Er : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases (fun b => (E a b).re) (fun b => -(E a b).im) c)
        (fun a => Fin.addCases (fun b => (E a b).im) (fun b => (E a b).re) c) r;
    Q i j = (16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Er i j := by
  intro idx tab Q h Fn Mn E Er
  change CPhysLow074Mode3Rows18_19Clearing240.Q z i j = scale z * CPhysLow074Mode3Rows18_19Clearing240.Er z i j
  exact assembled_row_18 z hz0 hz1 i j hi

theorem literal_low074_mode_3_row_19
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 19 ∨ i.val = 43) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let tab : Fin 8 → B557.Raw3 := ![B074.Q_n3g0, B074.Q_n3g1, B074.Q_n3g2, B074.Q_n3g3, B074.Q_n3g4, B074.Q_n3g5, B074.Q_n3g6, B074.Q_n3g7];
    let Q : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z
      else 0;
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let Fn : Matrix (Fin 24) (Fin 24) ℂ :=
      (Complex.I * (3 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let Mn : Matrix (Fin 24) (Fin 24) ℂ :=
      (3 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
        Complex.I • CPhysOutputHermitianSymmetries134.lift G;
    let E : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) • (Fn.conjTranspose * Fn) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 +
      (2 : ℂ) • Mn - ((h ^ 2 / p h : ℝ) : ℂ) • (Mn * Mn);
    let Er : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases (fun b => (E a b).re) (fun b => -(E a b).im) c)
        (fun a => Fin.addCases (fun b => (E a b).im) (fun b => (E a b).re) c) r;
    Q i j = (16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Er i j := by
  intro idx tab Q h Fn Mn E Er
  change CPhysLow074Mode3Rows18_19Clearing240.Q z i j = scale z * CPhysLow074Mode3Rows18_19Clearing240.Er z i j
  exact assembled_row_19 z hz0 hz1 i j hi
end CPhysLow074Mode3Rows18_19Clearing240
