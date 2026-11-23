import CPhysLow074Mode3Rows08_09PortPrimitives240
import CPhysLow074Mode3Rows08_09PortChart240
import CPhysLow074Mode3Rows08_09PortCertificate240
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows08_09Clearing240
noncomputable def Er (z : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ := fun r c =>
  Fin.addCases
    (fun a => Fin.addCases (fun b => (E (hh z) a b).re) (fun b => -(E (hh z) a b).im) c)
    (fun a => Fin.addCases (fun b => (E (hh z) a b).im) (fun b => (E (hh z) a b).re) c) r

theorem entry_8_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 0 = scale z * Er z 8 0 := by
  rw [Q_8_0]
  change B557.pev [0] z = scale z * (E (hh z) 8 0).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_0, GL_8_0, LL_8_0, C4_8_0, C2_8_0, C1_8_0, C0_8_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 1 = scale z * Er z 8 1 := by
  rw [Q_8_1]
  change B557.pev [0] z = scale z * (E (hh z) 8 1).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_1, GL_8_1, LL_8_1, C4_8_1, C2_8_1, C1_8_1, C0_8_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 2 = scale z * Er z 8 2 := by
  rw [Q_8_2]
  change B557.pev [0] z = scale z * (E (hh z) 8 2).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_2, GL_8_2, LL_8_2, C4_8_2, C2_8_2, C1_8_2, C0_8_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 3 = scale z * Er z 8 3 := by
  rw [Q_8_3]
  change B557.pev [0] z = scale z * (E (hh z) 8 3).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_3, GL_8_3, LL_8_3, C4_8_3, C2_8_3, C1_8_3, C0_8_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 4 = scale z * Er z 8 4 := by
  rw [Q_8_4]
  change B557.pev [0] z = scale z * (E (hh z) 8 4).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_4, GL_8_4, LL_8_4, C4_8_4, C2_8_4, C1_8_4, C0_8_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 5 = scale z * Er z 8 5 := by
  rw [Q_8_5]
  change B557.pev [0] z = scale z * (E (hh z) 8 5).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_5, GL_8_5, LL_8_5, C4_8_5, C2_8_5, C1_8_5, C0_8_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 6 = scale z * Er z 8 6 := by
  rw [Q_8_6]
  change B557.pev [0] z = scale z * (E (hh z) 8 6).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_6, GL_8_6, LL_8_6, C4_8_6, C2_8_6, C1_8_6, C0_8_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 7 = scale z * Er z 8 7 := by
  rw [Q_8_7]
  change B557.pev [0] z = scale z * (E (hh z) 8 7).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_7, GL_8_7, LL_8_7, C4_8_7, C2_8_7, C1_8_7, C0_8_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 8 = scale z * Er z 8 8 := by
  rw [Q_8_8]
  change B557.pev [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] z = scale z * (E (hh z) 8 8).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_8, GL_8_8, LL_8_8, C4_8_8, C2_8_8, C1_8_8, C0_8_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 9 = scale z * Er z 8 9 := by
  rw [Q_8_9]
  change B557.pev [0] z = scale z * (E (hh z) 8 9).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_9, GL_8_9, LL_8_9, C4_8_9, C2_8_9, C1_8_9, C0_8_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 10 = scale z * Er z 8 10 := by
  rw [Q_8_10]
  change B557.pev [0] z = scale z * (E (hh z) 8 10).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_10, GL_8_10, LL_8_10, C4_8_10, C2_8_10, C1_8_10, C0_8_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 11 = scale z * Er z 8 11 := by
  rw [Q_8_11]
  change B557.pev [0] z = scale z * (E (hh z) 8 11).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_11, GL_8_11, LL_8_11, C4_8_11, C2_8_11, C1_8_11, C0_8_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 12 = scale z * Er z 8 12 := by
  rw [Q_8_12]
  change B557.pev [0] z = scale z * (E (hh z) 8 12).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_12, GL_8_12, LL_8_12, C4_8_12, C2_8_12, C1_8_12, C0_8_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 13 = scale z * Er z 8 13 := by
  rw [Q_8_13]
  change B557.pev [0] z = scale z * (E (hh z) 8 13).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_13, GL_8_13, LL_8_13, C4_8_13, C2_8_13, C1_8_13, C0_8_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 14 = scale z * Er z 8 14 := by
  rw [Q_8_14]
  change B557.pev [0] z = scale z * (E (hh z) 8 14).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_14, GL_8_14, LL_8_14, C4_8_14, C2_8_14, C1_8_14, C0_8_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 15 = scale z * Er z 8 15 := by
  rw [Q_8_15]
  change B557.pev [0] z = scale z * (E (hh z) 8 15).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_15, GL_8_15, LL_8_15, C4_8_15, C2_8_15, C1_8_15, C0_8_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 16 = scale z * Er z 8 16 := by
  rw [Q_8_16]
  change B557.pev [0] z = scale z * (E (hh z) 8 16).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_16, GL_8_16, LL_8_16, C4_8_16, C2_8_16, C1_8_16, C0_8_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 17 = scale z * Er z 8 17 := by
  rw [Q_8_17]
  change B557.pev [0] z = scale z * (E (hh z) 8 17).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_17, GL_8_17, LL_8_17, C4_8_17, C2_8_17, C1_8_17, C0_8_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 18 = scale z * Er z 8 18 := by
  rw [Q_8_18]
  change B557.pev [0] z = scale z * (E (hh z) 8 18).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_18, GL_8_18, LL_8_18, C4_8_18, C2_8_18, C1_8_18, C0_8_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 19 = scale z * Er z 8 19 := by
  rw [Q_8_19]
  change B557.pev [0] z = scale z * (E (hh z) 8 19).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_19, GL_8_19, LL_8_19, C4_8_19, C2_8_19, C1_8_19, C0_8_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 20 = scale z * Er z 8 20 := by
  rw [Q_8_20]
  change B557.pev [0] z = scale z * (E (hh z) 8 20).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_20, GL_8_20, LL_8_20, C4_8_20, C2_8_20, C1_8_20, C0_8_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 21 = scale z * Er z 8 21 := by
  rw [Q_8_21]
  change B557.pev [0] z = scale z * (E (hh z) 8 21).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_21, GL_8_21, LL_8_21, C4_8_21, C2_8_21, C1_8_21, C0_8_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 22 = scale z * Er z 8 22 := by
  rw [Q_8_22]
  change B557.pev [0, 0, 288, 0, 576, 0, -800, 0, -128, 0, -800, 0, 576, 0, 288, 0, 0] z = scale z * (E (hh z) 8 22).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_22, GL_8_22, LL_8_22, C4_8_22, C2_8_22, C1_8_22, C0_8_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 23 = scale z * Er z 8 23 := by
  rw [Q_8_23]
  change B557.pev [0] z = scale z * (E (hh z) 8 23).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_23, GL_8_23, LL_8_23, C4_8_23, C2_8_23, C1_8_23, C0_8_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 24 = scale z * Er z 8 24 := by
  rw [Q_8_24]
  change B557.pev [0] z = scale z * -(E (hh z) 8 0).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_0, L_8_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 25 = scale z * Er z 8 25 := by
  rw [Q_8_25]
  change B557.pev [0] z = scale z * -(E (hh z) 8 1).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_1, L_8_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 26 = scale z * Er z 8 26 := by
  rw [Q_8_26]
  change B557.pev [0] z = scale z * -(E (hh z) 8 2).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_2, L_8_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 27 = scale z * Er z 8 27 := by
  rw [Q_8_27]
  change B557.pev [0] z = scale z * -(E (hh z) 8 3).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_3, L_8_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 28 = scale z * Er z 8 28 := by
  rw [Q_8_28]
  change B557.pev [0] z = scale z * -(E (hh z) 8 4).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_4, L_8_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 29 = scale z * Er z 8 29 := by
  rw [Q_8_29]
  change B557.pev [0] z = scale z * -(E (hh z) 8 5).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_5, L_8_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 30 = scale z * Er z 8 30 := by
  rw [Q_8_30]
  change B557.pev [0] z = scale z * -(E (hh z) 8 6).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_6, L_8_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 31 = scale z * Er z 8 31 := by
  rw [Q_8_31]
  change B557.pev [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] z = scale z * -(E (hh z) 8 7).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_7, L_8_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 32 = scale z * Er z 8 32 := by
  rw [Q_8_32]
  change B557.pev [0] z = scale z * -(E (hh z) 8 8).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_8, L_8_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 33 = scale z * Er z 8 33 := by
  rw [Q_8_33]
  change B557.pev [0] z = scale z * -(E (hh z) 8 9).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_9, L_8_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 34 = scale z * Er z 8 34 := by
  rw [Q_8_34]
  change B557.pev [0] z = scale z * -(E (hh z) 8 10).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_10, L_8_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 35 = scale z * Er z 8 35 := by
  rw [Q_8_35]
  change B557.pev [0] z = scale z * -(E (hh z) 8 11).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_11, L_8_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 36 = scale z * Er z 8 36 := by
  rw [Q_8_36]
  change B557.pev [0] z = scale z * -(E (hh z) 8 12).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_12, L_8_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 37 = scale z * Er z 8 37 := by
  rw [Q_8_37]
  change B557.pev [0] z = scale z * -(E (hh z) 8 13).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_13, L_8_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 38 = scale z * Er z 8 38 := by
  rw [Q_8_38]
  change B557.pev [0] z = scale z * -(E (hh z) 8 14).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_14, L_8_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 39 = scale z * Er z 8 39 := by
  rw [Q_8_39]
  change B557.pev [0] z = scale z * -(E (hh z) 8 15).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_15, L_8_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 40 = scale z * Er z 8 40 := by
  rw [Q_8_40]
  change B557.pev [0] z = scale z * -(E (hh z) 8 16).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_16, L_8_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 41 = scale z * Er z 8 41 := by
  rw [Q_8_41]
  change B557.pev [0] z = scale z * -(E (hh z) 8 17).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_17, L_8_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 42 = scale z * Er z 8 42 := by
  rw [Q_8_42]
  change B557.pev [0] z = scale z * -(E (hh z) 8 18).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_18, L_8_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 43 = scale z * Er z 8 43 := by
  rw [Q_8_43]
  change B557.pev [0] z = scale z * -(E (hh z) 8 19).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_19, L_8_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 44 = scale z * Er z 8 44 := by
  rw [Q_8_44]
  change B557.pev [0] z = scale z * -(E (hh z) 8 20).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_20, L_8_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 45 = scale z * Er z 8 45 := by
  rw [Q_8_45]
  change B557.pev [0] z = scale z * -(E (hh z) 8 21).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_21, L_8_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 46 = scale z * Er z 8 46 := by
  rw [Q_8_46]
  change B557.pev [0] z = scale z * -(E (hh z) 8 22).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_22, L_8_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_8_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 8 47 = scale z * Er z 8 47 := by
  rw [Q_8_47]
  change B557.pev [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] z = scale z * -(E (hh z) 8 23).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_8_23, L_8_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 0 = scale z * Er z 32 0 := by
  rw [Q_32_0]
  change B557.pev [0] z = scale z * (E (hh z) 8 0).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_0, L_8_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 1 = scale z * Er z 32 1 := by
  rw [Q_32_1]
  change B557.pev [0] z = scale z * (E (hh z) 8 1).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_1, L_8_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 2 = scale z * Er z 32 2 := by
  rw [Q_32_2]
  change B557.pev [0] z = scale z * (E (hh z) 8 2).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_2, L_8_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 3 = scale z * Er z 32 3 := by
  rw [Q_32_3]
  change B557.pev [0] z = scale z * (E (hh z) 8 3).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_3, L_8_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 4 = scale z * Er z 32 4 := by
  rw [Q_32_4]
  change B557.pev [0] z = scale z * (E (hh z) 8 4).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_4, L_8_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 5 = scale z * Er z 32 5 := by
  rw [Q_32_5]
  change B557.pev [0] z = scale z * (E (hh z) 8 5).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_5, L_8_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 6 = scale z * Er z 32 6 := by
  rw [Q_32_6]
  change B557.pev [0] z = scale z * (E (hh z) 8 6).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_6, L_8_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 7 = scale z * Er z 32 7 := by
  rw [Q_32_7]
  change B557.pev [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] z = scale z * (E (hh z) 8 7).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_7, L_8_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 8 = scale z * Er z 32 8 := by
  rw [Q_32_8]
  change B557.pev [0] z = scale z * (E (hh z) 8 8).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_8, L_8_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 9 = scale z * Er z 32 9 := by
  rw [Q_32_9]
  change B557.pev [0] z = scale z * (E (hh z) 8 9).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_9, L_8_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 10 = scale z * Er z 32 10 := by
  rw [Q_32_10]
  change B557.pev [0] z = scale z * (E (hh z) 8 10).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_10, L_8_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 11 = scale z * Er z 32 11 := by
  rw [Q_32_11]
  change B557.pev [0] z = scale z * (E (hh z) 8 11).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_11, L_8_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 12 = scale z * Er z 32 12 := by
  rw [Q_32_12]
  change B557.pev [0] z = scale z * (E (hh z) 8 12).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_12, L_8_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 13 = scale z * Er z 32 13 := by
  rw [Q_32_13]
  change B557.pev [0] z = scale z * (E (hh z) 8 13).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_13, L_8_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 14 = scale z * Er z 32 14 := by
  rw [Q_32_14]
  change B557.pev [0] z = scale z * (E (hh z) 8 14).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_14, L_8_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 15 = scale z * Er z 32 15 := by
  rw [Q_32_15]
  change B557.pev [0] z = scale z * (E (hh z) 8 15).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_15, L_8_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 16 = scale z * Er z 32 16 := by
  rw [Q_32_16]
  change B557.pev [0] z = scale z * (E (hh z) 8 16).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_16, L_8_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 17 = scale z * Er z 32 17 := by
  rw [Q_32_17]
  change B557.pev [0] z = scale z * (E (hh z) 8 17).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_17, L_8_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 18 = scale z * Er z 32 18 := by
  rw [Q_32_18]
  change B557.pev [0] z = scale z * (E (hh z) 8 18).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_18, L_8_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 19 = scale z * Er z 32 19 := by
  rw [Q_32_19]
  change B557.pev [0] z = scale z * (E (hh z) 8 19).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_19, L_8_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 20 = scale z * Er z 32 20 := by
  rw [Q_32_20]
  change B557.pev [0] z = scale z * (E (hh z) 8 20).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_20, L_8_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 21 = scale z * Er z 32 21 := by
  rw [Q_32_21]
  change B557.pev [0] z = scale z * (E (hh z) 8 21).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_21, L_8_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 22 = scale z * Er z 32 22 := by
  rw [Q_32_22]
  change B557.pev [0] z = scale z * (E (hh z) 8 22).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_22, L_8_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 23 = scale z * Er z 32 23 := by
  rw [Q_32_23]
  change B557.pev [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] z = scale z * (E (hh z) 8 23).im
  rw [cleared_im z hz0 hz1]
  rw [G_8_23, L_8_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 24 = scale z * Er z 32 24 := by
  rw [Q_32_24]
  change B557.pev [0] z = scale z * (E (hh z) 8 0).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_0, GL_8_0, LL_8_0, C4_8_0, C2_8_0, C1_8_0, C0_8_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 25 = scale z * Er z 32 25 := by
  rw [Q_32_25]
  change B557.pev [0] z = scale z * (E (hh z) 8 1).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_1, GL_8_1, LL_8_1, C4_8_1, C2_8_1, C1_8_1, C0_8_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 26 = scale z * Er z 32 26 := by
  rw [Q_32_26]
  change B557.pev [0] z = scale z * (E (hh z) 8 2).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_2, GL_8_2, LL_8_2, C4_8_2, C2_8_2, C1_8_2, C0_8_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 27 = scale z * Er z 32 27 := by
  rw [Q_32_27]
  change B557.pev [0] z = scale z * (E (hh z) 8 3).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_3, GL_8_3, LL_8_3, C4_8_3, C2_8_3, C1_8_3, C0_8_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 28 = scale z * Er z 32 28 := by
  rw [Q_32_28]
  change B557.pev [0] z = scale z * (E (hh z) 8 4).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_4, GL_8_4, LL_8_4, C4_8_4, C2_8_4, C1_8_4, C0_8_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 29 = scale z * Er z 32 29 := by
  rw [Q_32_29]
  change B557.pev [0] z = scale z * (E (hh z) 8 5).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_5, GL_8_5, LL_8_5, C4_8_5, C2_8_5, C1_8_5, C0_8_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 30 = scale z * Er z 32 30 := by
  rw [Q_32_30]
  change B557.pev [0] z = scale z * (E (hh z) 8 6).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_6, GL_8_6, LL_8_6, C4_8_6, C2_8_6, C1_8_6, C0_8_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 31 = scale z * Er z 32 31 := by
  rw [Q_32_31]
  change B557.pev [0] z = scale z * (E (hh z) 8 7).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_7, GL_8_7, LL_8_7, C4_8_7, C2_8_7, C1_8_7, C0_8_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 32 = scale z * Er z 32 32 := by
  rw [Q_32_32]
  change B557.pev [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] z = scale z * (E (hh z) 8 8).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_8, GL_8_8, LL_8_8, C4_8_8, C2_8_8, C1_8_8, C0_8_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 33 = scale z * Er z 32 33 := by
  rw [Q_32_33]
  change B557.pev [0] z = scale z * (E (hh z) 8 9).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_9, GL_8_9, LL_8_9, C4_8_9, C2_8_9, C1_8_9, C0_8_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 34 = scale z * Er z 32 34 := by
  rw [Q_32_34]
  change B557.pev [0] z = scale z * (E (hh z) 8 10).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_10, GL_8_10, LL_8_10, C4_8_10, C2_8_10, C1_8_10, C0_8_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 35 = scale z * Er z 32 35 := by
  rw [Q_32_35]
  change B557.pev [0] z = scale z * (E (hh z) 8 11).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_11, GL_8_11, LL_8_11, C4_8_11, C2_8_11, C1_8_11, C0_8_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 36 = scale z * Er z 32 36 := by
  rw [Q_32_36]
  change B557.pev [0] z = scale z * (E (hh z) 8 12).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_12, GL_8_12, LL_8_12, C4_8_12, C2_8_12, C1_8_12, C0_8_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 37 = scale z * Er z 32 37 := by
  rw [Q_32_37]
  change B557.pev [0] z = scale z * (E (hh z) 8 13).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_13, GL_8_13, LL_8_13, C4_8_13, C2_8_13, C1_8_13, C0_8_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 38 = scale z * Er z 32 38 := by
  rw [Q_32_38]
  change B557.pev [0] z = scale z * (E (hh z) 8 14).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_14, GL_8_14, LL_8_14, C4_8_14, C2_8_14, C1_8_14, C0_8_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 39 = scale z * Er z 32 39 := by
  rw [Q_32_39]
  change B557.pev [0] z = scale z * (E (hh z) 8 15).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_15, GL_8_15, LL_8_15, C4_8_15, C2_8_15, C1_8_15, C0_8_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 40 = scale z * Er z 32 40 := by
  rw [Q_32_40]
  change B557.pev [0] z = scale z * (E (hh z) 8 16).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_16, GL_8_16, LL_8_16, C4_8_16, C2_8_16, C1_8_16, C0_8_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 41 = scale z * Er z 32 41 := by
  rw [Q_32_41]
  change B557.pev [0] z = scale z * (E (hh z) 8 17).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_17, GL_8_17, LL_8_17, C4_8_17, C2_8_17, C1_8_17, C0_8_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 42 = scale z * Er z 32 42 := by
  rw [Q_32_42]
  change B557.pev [0] z = scale z * (E (hh z) 8 18).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_18, GL_8_18, LL_8_18, C4_8_18, C2_8_18, C1_8_18, C0_8_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 43 = scale z * Er z 32 43 := by
  rw [Q_32_43]
  change B557.pev [0] z = scale z * (E (hh z) 8 19).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_19, GL_8_19, LL_8_19, C4_8_19, C2_8_19, C1_8_19, C0_8_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 44 = scale z * Er z 32 44 := by
  rw [Q_32_44]
  change B557.pev [0] z = scale z * (E (hh z) 8 20).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_20, GL_8_20, LL_8_20, C4_8_20, C2_8_20, C1_8_20, C0_8_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 45 = scale z * Er z 32 45 := by
  rw [Q_32_45]
  change B557.pev [0] z = scale z * (E (hh z) 8 21).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_21, GL_8_21, LL_8_21, C4_8_21, C2_8_21, C1_8_21, C0_8_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 46 = scale z * Er z 32 46 := by
  rw [Q_32_46]
  change B557.pev [0, 0, 288, 0, 576, 0, -800, 0, -128, 0, -800, 0, 576, 0, 288, 0, 0] z = scale z * (E (hh z) 8 22).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_22, GL_8_22, LL_8_22, C4_8_22, C2_8_22, C1_8_22, C0_8_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_32_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 32 47 = scale z * Er z 32 47 := by
  rw [Q_32_47]
  change B557.pev [0] z = scale z * (E (hh z) 8 23).re
  rw [cleared_re z hz0 hz1]
  rw [GG_8_23, GL_8_23, LL_8_23, C4_8_23, C2_8_23, C1_8_23, C0_8_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 0 = scale z * Er z 9 0 := by
  rw [Q_9_0]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 9 0).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_0, GL_9_0, LL_9_0, C4_9_0, C2_9_0, C1_9_0, C0_9_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 1 = scale z * Er z 9 1 := by
  rw [Q_9_1]
  change B557.pev [0] z = scale z * (E (hh z) 9 1).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_1, GL_9_1, LL_9_1, C4_9_1, C2_9_1, C1_9_1, C0_9_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 2 = scale z * Er z 9 2 := by
  rw [Q_9_2]
  change B557.pev [0] z = scale z * (E (hh z) 9 2).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_2, GL_9_2, LL_9_2, C4_9_2, C2_9_2, C1_9_2, C0_9_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 3 = scale z * Er z 9 3 := by
  rw [Q_9_3]
  change B557.pev [0] z = scale z * (E (hh z) 9 3).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_3, GL_9_3, LL_9_3, C4_9_3, C2_9_3, C1_9_3, C0_9_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 4 = scale z * Er z 9 4 := by
  rw [Q_9_4]
  change B557.pev [0] z = scale z * (E (hh z) 9 4).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_4, GL_9_4, LL_9_4, C4_9_4, C2_9_4, C1_9_4, C0_9_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 5 = scale z * Er z 9 5 := by
  rw [Q_9_5]
  change B557.pev [0] z = scale z * (E (hh z) 9 5).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_5, GL_9_5, LL_9_5, C4_9_5, C2_9_5, C1_9_5, C0_9_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 6 = scale z * Er z 9 6 := by
  rw [Q_9_6]
  change B557.pev [0] z = scale z * (E (hh z) 9 6).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_6, GL_9_6, LL_9_6, C4_9_6, C2_9_6, C1_9_6, C0_9_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 7 = scale z * Er z 9 7 := by
  rw [Q_9_7]
  change B557.pev [0] z = scale z * (E (hh z) 9 7).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_7, GL_9_7, LL_9_7, C4_9_7, C2_9_7, C1_9_7, C0_9_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 8 = scale z * Er z 9 8 := by
  rw [Q_9_8]
  change B557.pev [0] z = scale z * (E (hh z) 9 8).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_8, GL_9_8, LL_9_8, C4_9_8, C2_9_8, C1_9_8, C0_9_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 9 = scale z * Er z 9 9 := by
  rw [Q_9_9]
  change B557.pev [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] z = scale z * (E (hh z) 9 9).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_9, GL_9_9, LL_9_9, C4_9_9, C2_9_9, C1_9_9, C0_9_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 10 = scale z * Er z 9 10 := by
  rw [Q_9_10]
  change B557.pev [0] z = scale z * (E (hh z) 9 10).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_10, GL_9_10, LL_9_10, C4_9_10, C2_9_10, C1_9_10, C0_9_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 11 = scale z * Er z 9 11 := by
  rw [Q_9_11]
  change B557.pev [0] z = scale z * (E (hh z) 9 11).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_11, GL_9_11, LL_9_11, C4_9_11, C2_9_11, C1_9_11, C0_9_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 12 = scale z * Er z 9 12 := by
  rw [Q_9_12]
  change B557.pev [0] z = scale z * (E (hh z) 9 12).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_12, GL_9_12, LL_9_12, C4_9_12, C2_9_12, C1_9_12, C0_9_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 13 = scale z * Er z 9 13 := by
  rw [Q_9_13]
  change B557.pev [0] z = scale z * (E (hh z) 9 13).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_13, GL_9_13, LL_9_13, C4_9_13, C2_9_13, C1_9_13, C0_9_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 14 = scale z * Er z 9 14 := by
  rw [Q_9_14]
  change B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z = scale z * (E (hh z) 9 14).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_14, GL_9_14, LL_9_14, C4_9_14, C2_9_14, C1_9_14, C0_9_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 15 = scale z * Er z 9 15 := by
  rw [Q_9_15]
  change B557.pev [0] z = scale z * (E (hh z) 9 15).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_15, GL_9_15, LL_9_15, C4_9_15, C2_9_15, C1_9_15, C0_9_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 16 = scale z * Er z 9 16 := by
  rw [Q_9_16]
  change B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z = scale z * (E (hh z) 9 16).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_16, GL_9_16, LL_9_16, C4_9_16, C2_9_16, C1_9_16, C0_9_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 17 = scale z * Er z 9 17 := by
  rw [Q_9_17]
  change B557.pev [0] z = scale z * (E (hh z) 9 17).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_17, GL_9_17, LL_9_17, C4_9_17, C2_9_17, C1_9_17, C0_9_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 18 = scale z * Er z 9 18 := by
  rw [Q_9_18]
  change B557.pev [0] z = scale z * (E (hh z) 9 18).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_18, GL_9_18, LL_9_18, C4_9_18, C2_9_18, C1_9_18, C0_9_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 19 = scale z * Er z 9 19 := by
  rw [Q_9_19]
  change B557.pev [0] z = scale z * (E (hh z) 9 19).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_19, GL_9_19, LL_9_19, C4_9_19, C2_9_19, C1_9_19, C0_9_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 20 = scale z * Er z 9 20 := by
  rw [Q_9_20]
  change B557.pev [0] z = scale z * (E (hh z) 9 20).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_20, GL_9_20, LL_9_20, C4_9_20, C2_9_20, C1_9_20, C0_9_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 21 = scale z * Er z 9 21 := by
  rw [Q_9_21]
  change B557.pev [0] z = scale z * (E (hh z) 9 21).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_21, GL_9_21, LL_9_21, C4_9_21, C2_9_21, C1_9_21, C0_9_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 22 = scale z * Er z 9 22 := by
  rw [Q_9_22]
  change B557.pev [0] z = scale z * (E (hh z) 9 22).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_22, GL_9_22, LL_9_22, C4_9_22, C2_9_22, C1_9_22, C0_9_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 23 = scale z * Er z 9 23 := by
  rw [Q_9_23]
  change B557.pev [0] z = scale z * (E (hh z) 9 23).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_23, GL_9_23, LL_9_23, C4_9_23, C2_9_23, C1_9_23, C0_9_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 24 = scale z * Er z 9 24 := by
  rw [Q_9_24]
  change B557.pev [0] z = scale z * -(E (hh z) 9 0).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_0, L_9_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 25 = scale z * Er z 9 25 := by
  rw [Q_9_25]
  change B557.pev [0] z = scale z * -(E (hh z) 9 1).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_1, L_9_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 26 = scale z * Er z 9 26 := by
  rw [Q_9_26]
  change B557.pev [0] z = scale z * -(E (hh z) 9 2).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_2, L_9_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 27 = scale z * Er z 9 27 := by
  rw [Q_9_27]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * -(E (hh z) 9 3).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_3, L_9_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 28 = scale z * Er z 9 28 := by
  rw [Q_9_28]
  change B557.pev [0] z = scale z * -(E (hh z) 9 4).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_4, L_9_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 29 = scale z * Er z 9 29 := by
  rw [Q_9_29]
  change B557.pev [0] z = scale z * -(E (hh z) 9 5).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_5, L_9_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 30 = scale z * Er z 9 30 := by
  rw [Q_9_30]
  change B557.pev [0] z = scale z * -(E (hh z) 9 6).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_6, L_9_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 31 = scale z * Er z 9 31 := by
  rw [Q_9_31]
  change B557.pev [0] z = scale z * -(E (hh z) 9 7).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_7, L_9_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 32 = scale z * Er z 9 32 := by
  rw [Q_9_32]
  change B557.pev [0] z = scale z * -(E (hh z) 9 8).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_8, L_9_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 33 = scale z * Er z 9 33 := by
  rw [Q_9_33]
  change B557.pev [0] z = scale z * -(E (hh z) 9 9).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_9, L_9_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 34 = scale z * Er z 9 34 := by
  rw [Q_9_34]
  change B557.pev [0] z = scale z * -(E (hh z) 9 10).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_10, L_9_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 35 = scale z * Er z 9 35 := by
  rw [Q_9_35]
  change B557.pev [0] z = scale z * -(E (hh z) 9 11).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_11, L_9_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 36 = scale z * Er z 9 36 := by
  rw [Q_9_36]
  change B557.pev [0] z = scale z * -(E (hh z) 9 12).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_12, L_9_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 37 = scale z * Er z 9 37 := by
  rw [Q_9_37]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * -(E (hh z) 9 13).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_13, L_9_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 38 = scale z * Er z 9 38 := by
  rw [Q_9_38]
  change B557.pev [0] z = scale z * -(E (hh z) 9 14).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_14, L_9_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 39 = scale z * Er z 9 39 := by
  rw [Q_9_39]
  change B557.pev [0] z = scale z * -(E (hh z) 9 15).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_15, L_9_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 40 = scale z * Er z 9 40 := by
  rw [Q_9_40]
  change B557.pev [0] z = scale z * -(E (hh z) 9 16).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_16, L_9_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 41 = scale z * Er z 9 41 := by
  rw [Q_9_41]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * -(E (hh z) 9 17).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_17, L_9_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 42 = scale z * Er z 9 42 := by
  rw [Q_9_42]
  change B557.pev [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] z = scale z * -(E (hh z) 9 18).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_18, L_9_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 43 = scale z * Er z 9 43 := by
  rw [Q_9_43]
  change B557.pev [0] z = scale z * -(E (hh z) 9 19).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_19, L_9_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 44 = scale z * Er z 9 44 := by
  rw [Q_9_44]
  change B557.pev [0] z = scale z * -(E (hh z) 9 20).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_20, L_9_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 45 = scale z * Er z 9 45 := by
  rw [Q_9_45]
  change B557.pev [0] z = scale z * -(E (hh z) 9 21).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_21, L_9_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 46 = scale z * Er z 9 46 := by
  rw [Q_9_46]
  change B557.pev [0] z = scale z * -(E (hh z) 9 22).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_22, L_9_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_9_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 9 47 = scale z * Er z 9 47 := by
  rw [Q_9_47]
  change B557.pev [0] z = scale z * -(E (hh z) 9 23).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_9_23, L_9_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 0 = scale z * Er z 33 0 := by
  rw [Q_33_0]
  change B557.pev [0] z = scale z * (E (hh z) 9 0).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_0, L_9_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 1 = scale z * Er z 33 1 := by
  rw [Q_33_1]
  change B557.pev [0] z = scale z * (E (hh z) 9 1).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_1, L_9_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 2 = scale z * Er z 33 2 := by
  rw [Q_33_2]
  change B557.pev [0] z = scale z * (E (hh z) 9 2).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_2, L_9_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 3 = scale z * Er z 33 3 := by
  rw [Q_33_3]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 9 3).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_3, L_9_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 4 = scale z * Er z 33 4 := by
  rw [Q_33_4]
  change B557.pev [0] z = scale z * (E (hh z) 9 4).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_4, L_9_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 5 = scale z * Er z 33 5 := by
  rw [Q_33_5]
  change B557.pev [0] z = scale z * (E (hh z) 9 5).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_5, L_9_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 6 = scale z * Er z 33 6 := by
  rw [Q_33_6]
  change B557.pev [0] z = scale z * (E (hh z) 9 6).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_6, L_9_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 7 = scale z * Er z 33 7 := by
  rw [Q_33_7]
  change B557.pev [0] z = scale z * (E (hh z) 9 7).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_7, L_9_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 8 = scale z * Er z 33 8 := by
  rw [Q_33_8]
  change B557.pev [0] z = scale z * (E (hh z) 9 8).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_8, L_9_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 9 = scale z * Er z 33 9 := by
  rw [Q_33_9]
  change B557.pev [0] z = scale z * (E (hh z) 9 9).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_9, L_9_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 10 = scale z * Er z 33 10 := by
  rw [Q_33_10]
  change B557.pev [0] z = scale z * (E (hh z) 9 10).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_10, L_9_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 11 = scale z * Er z 33 11 := by
  rw [Q_33_11]
  change B557.pev [0] z = scale z * (E (hh z) 9 11).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_11, L_9_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 12 = scale z * Er z 33 12 := by
  rw [Q_33_12]
  change B557.pev [0] z = scale z * (E (hh z) 9 12).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_12, L_9_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 13 = scale z * Er z 33 13 := by
  rw [Q_33_13]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 9 13).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_13, L_9_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 14 = scale z * Er z 33 14 := by
  rw [Q_33_14]
  change B557.pev [0] z = scale z * (E (hh z) 9 14).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_14, L_9_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 15 = scale z * Er z 33 15 := by
  rw [Q_33_15]
  change B557.pev [0] z = scale z * (E (hh z) 9 15).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_15, L_9_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 16 = scale z * Er z 33 16 := by
  rw [Q_33_16]
  change B557.pev [0] z = scale z * (E (hh z) 9 16).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_16, L_9_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 17 = scale z * Er z 33 17 := by
  rw [Q_33_17]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 9 17).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_17, L_9_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 18 = scale z * Er z 33 18 := by
  rw [Q_33_18]
  change B557.pev [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] z = scale z * (E (hh z) 9 18).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_18, L_9_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 19 = scale z * Er z 33 19 := by
  rw [Q_33_19]
  change B557.pev [0] z = scale z * (E (hh z) 9 19).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_19, L_9_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 20 = scale z * Er z 33 20 := by
  rw [Q_33_20]
  change B557.pev [0] z = scale z * (E (hh z) 9 20).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_20, L_9_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 21 = scale z * Er z 33 21 := by
  rw [Q_33_21]
  change B557.pev [0] z = scale z * (E (hh z) 9 21).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_21, L_9_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 22 = scale z * Er z 33 22 := by
  rw [Q_33_22]
  change B557.pev [0] z = scale z * (E (hh z) 9 22).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_22, L_9_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 23 = scale z * Er z 33 23 := by
  rw [Q_33_23]
  change B557.pev [0] z = scale z * (E (hh z) 9 23).im
  rw [cleared_im z hz0 hz1]
  rw [G_9_23, L_9_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 24 = scale z * Er z 33 24 := by
  rw [Q_33_24]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 9 0).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_0, GL_9_0, LL_9_0, C4_9_0, C2_9_0, C1_9_0, C0_9_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 25 = scale z * Er z 33 25 := by
  rw [Q_33_25]
  change B557.pev [0] z = scale z * (E (hh z) 9 1).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_1, GL_9_1, LL_9_1, C4_9_1, C2_9_1, C1_9_1, C0_9_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 26 = scale z * Er z 33 26 := by
  rw [Q_33_26]
  change B557.pev [0] z = scale z * (E (hh z) 9 2).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_2, GL_9_2, LL_9_2, C4_9_2, C2_9_2, C1_9_2, C0_9_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 27 = scale z * Er z 33 27 := by
  rw [Q_33_27]
  change B557.pev [0] z = scale z * (E (hh z) 9 3).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_3, GL_9_3, LL_9_3, C4_9_3, C2_9_3, C1_9_3, C0_9_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 28 = scale z * Er z 33 28 := by
  rw [Q_33_28]
  change B557.pev [0] z = scale z * (E (hh z) 9 4).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_4, GL_9_4, LL_9_4, C4_9_4, C2_9_4, C1_9_4, C0_9_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 29 = scale z * Er z 33 29 := by
  rw [Q_33_29]
  change B557.pev [0] z = scale z * (E (hh z) 9 5).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_5, GL_9_5, LL_9_5, C4_9_5, C2_9_5, C1_9_5, C0_9_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 30 = scale z * Er z 33 30 := by
  rw [Q_33_30]
  change B557.pev [0] z = scale z * (E (hh z) 9 6).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_6, GL_9_6, LL_9_6, C4_9_6, C2_9_6, C1_9_6, C0_9_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 31 = scale z * Er z 33 31 := by
  rw [Q_33_31]
  change B557.pev [0] z = scale z * (E (hh z) 9 7).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_7, GL_9_7, LL_9_7, C4_9_7, C2_9_7, C1_9_7, C0_9_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 32 = scale z * Er z 33 32 := by
  rw [Q_33_32]
  change B557.pev [0] z = scale z * (E (hh z) 9 8).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_8, GL_9_8, LL_9_8, C4_9_8, C2_9_8, C1_9_8, C0_9_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 33 = scale z * Er z 33 33 := by
  rw [Q_33_33]
  change B557.pev [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] z = scale z * (E (hh z) 9 9).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_9, GL_9_9, LL_9_9, C4_9_9, C2_9_9, C1_9_9, C0_9_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 34 = scale z * Er z 33 34 := by
  rw [Q_33_34]
  change B557.pev [0] z = scale z * (E (hh z) 9 10).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_10, GL_9_10, LL_9_10, C4_9_10, C2_9_10, C1_9_10, C0_9_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 35 = scale z * Er z 33 35 := by
  rw [Q_33_35]
  change B557.pev [0] z = scale z * (E (hh z) 9 11).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_11, GL_9_11, LL_9_11, C4_9_11, C2_9_11, C1_9_11, C0_9_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 36 = scale z * Er z 33 36 := by
  rw [Q_33_36]
  change B557.pev [0] z = scale z * (E (hh z) 9 12).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_12, GL_9_12, LL_9_12, C4_9_12, C2_9_12, C1_9_12, C0_9_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 37 = scale z * Er z 33 37 := by
  rw [Q_33_37]
  change B557.pev [0] z = scale z * (E (hh z) 9 13).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_13, GL_9_13, LL_9_13, C4_9_13, C2_9_13, C1_9_13, C0_9_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 38 = scale z * Er z 33 38 := by
  rw [Q_33_38]
  change B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z = scale z * (E (hh z) 9 14).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_14, GL_9_14, LL_9_14, C4_9_14, C2_9_14, C1_9_14, C0_9_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 39 = scale z * Er z 33 39 := by
  rw [Q_33_39]
  change B557.pev [0] z = scale z * (E (hh z) 9 15).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_15, GL_9_15, LL_9_15, C4_9_15, C2_9_15, C1_9_15, C0_9_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 40 = scale z * Er z 33 40 := by
  rw [Q_33_40]
  change B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z = scale z * (E (hh z) 9 16).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_16, GL_9_16, LL_9_16, C4_9_16, C2_9_16, C1_9_16, C0_9_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 41 = scale z * Er z 33 41 := by
  rw [Q_33_41]
  change B557.pev [0] z = scale z * (E (hh z) 9 17).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_17, GL_9_17, LL_9_17, C4_9_17, C2_9_17, C1_9_17, C0_9_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 42 = scale z * Er z 33 42 := by
  rw [Q_33_42]
  change B557.pev [0] z = scale z * (E (hh z) 9 18).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_18, GL_9_18, LL_9_18, C4_9_18, C2_9_18, C1_9_18, C0_9_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 43 = scale z * Er z 33 43 := by
  rw [Q_33_43]
  change B557.pev [0] z = scale z * (E (hh z) 9 19).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_19, GL_9_19, LL_9_19, C4_9_19, C2_9_19, C1_9_19, C0_9_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 44 = scale z * Er z 33 44 := by
  rw [Q_33_44]
  change B557.pev [0] z = scale z * (E (hh z) 9 20).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_20, GL_9_20, LL_9_20, C4_9_20, C2_9_20, C1_9_20, C0_9_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 45 = scale z * Er z 33 45 := by
  rw [Q_33_45]
  change B557.pev [0] z = scale z * (E (hh z) 9 21).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_21, GL_9_21, LL_9_21, C4_9_21, C2_9_21, C1_9_21, C0_9_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 46 = scale z * Er z 33 46 := by
  rw [Q_33_46]
  change B557.pev [0] z = scale z * (E (hh z) 9 22).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_22, GL_9_22, LL_9_22, C4_9_22, C2_9_22, C1_9_22, C0_9_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem entry_33_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 33 47 = scale z * Er z 33 47 := by
  rw [Q_33_47]
  change B557.pev [0] z = scale z * (E (hh z) 9 23).re
  rw [cleared_re z hz0 hz1]
  rw [GG_9_23, GL_9_23, LL_9_23, C4_9_23, C2_9_23, C1_9_23, C0_9_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring

theorem assembled_row_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin 48) (hi : i.val = 8 ∨ i.val = 32) : Q z i j = scale z * Er z i j := by
  rcases hi with hi | hi
  · have he : i = (8 : Fin 48) := Fin.ext hi
    subst i
    fin_cases j
    · exact entry_8_0 z hz0 hz1
    · exact entry_8_1 z hz0 hz1
    · exact entry_8_2 z hz0 hz1
    · exact entry_8_3 z hz0 hz1
    · exact entry_8_4 z hz0 hz1
    · exact entry_8_5 z hz0 hz1
    · exact entry_8_6 z hz0 hz1
    · exact entry_8_7 z hz0 hz1
    · exact entry_8_8 z hz0 hz1
    · exact entry_8_9 z hz0 hz1
    · exact entry_8_10 z hz0 hz1
    · exact entry_8_11 z hz0 hz1
    · exact entry_8_12 z hz0 hz1
    · exact entry_8_13 z hz0 hz1
    · exact entry_8_14 z hz0 hz1
    · exact entry_8_15 z hz0 hz1
    · exact entry_8_16 z hz0 hz1
    · exact entry_8_17 z hz0 hz1
    · exact entry_8_18 z hz0 hz1
    · exact entry_8_19 z hz0 hz1
    · exact entry_8_20 z hz0 hz1
    · exact entry_8_21 z hz0 hz1
    · exact entry_8_22 z hz0 hz1
    · exact entry_8_23 z hz0 hz1
    · exact entry_8_24 z hz0 hz1
    · exact entry_8_25 z hz0 hz1
    · exact entry_8_26 z hz0 hz1
    · exact entry_8_27 z hz0 hz1
    · exact entry_8_28 z hz0 hz1
    · exact entry_8_29 z hz0 hz1
    · exact entry_8_30 z hz0 hz1
    · exact entry_8_31 z hz0 hz1
    · exact entry_8_32 z hz0 hz1
    · exact entry_8_33 z hz0 hz1
    · exact entry_8_34 z hz0 hz1
    · exact entry_8_35 z hz0 hz1
    · exact entry_8_36 z hz0 hz1
    · exact entry_8_37 z hz0 hz1
    · exact entry_8_38 z hz0 hz1
    · exact entry_8_39 z hz0 hz1
    · exact entry_8_40 z hz0 hz1
    · exact entry_8_41 z hz0 hz1
    · exact entry_8_42 z hz0 hz1
    · exact entry_8_43 z hz0 hz1
    · exact entry_8_44 z hz0 hz1
    · exact entry_8_45 z hz0 hz1
    · exact entry_8_46 z hz0 hz1
    · exact entry_8_47 z hz0 hz1
  · have he : i = (32 : Fin 48) := Fin.ext hi
    subst i
    fin_cases j
    · exact entry_32_0 z hz0 hz1
    · exact entry_32_1 z hz0 hz1
    · exact entry_32_2 z hz0 hz1
    · exact entry_32_3 z hz0 hz1
    · exact entry_32_4 z hz0 hz1
    · exact entry_32_5 z hz0 hz1
    · exact entry_32_6 z hz0 hz1
    · exact entry_32_7 z hz0 hz1
    · exact entry_32_8 z hz0 hz1
    · exact entry_32_9 z hz0 hz1
    · exact entry_32_10 z hz0 hz1
    · exact entry_32_11 z hz0 hz1
    · exact entry_32_12 z hz0 hz1
    · exact entry_32_13 z hz0 hz1
    · exact entry_32_14 z hz0 hz1
    · exact entry_32_15 z hz0 hz1
    · exact entry_32_16 z hz0 hz1
    · exact entry_32_17 z hz0 hz1
    · exact entry_32_18 z hz0 hz1
    · exact entry_32_19 z hz0 hz1
    · exact entry_32_20 z hz0 hz1
    · exact entry_32_21 z hz0 hz1
    · exact entry_32_22 z hz0 hz1
    · exact entry_32_23 z hz0 hz1
    · exact entry_32_24 z hz0 hz1
    · exact entry_32_25 z hz0 hz1
    · exact entry_32_26 z hz0 hz1
    · exact entry_32_27 z hz0 hz1
    · exact entry_32_28 z hz0 hz1
    · exact entry_32_29 z hz0 hz1
    · exact entry_32_30 z hz0 hz1
    · exact entry_32_31 z hz0 hz1
    · exact entry_32_32 z hz0 hz1
    · exact entry_32_33 z hz0 hz1
    · exact entry_32_34 z hz0 hz1
    · exact entry_32_35 z hz0 hz1
    · exact entry_32_36 z hz0 hz1
    · exact entry_32_37 z hz0 hz1
    · exact entry_32_38 z hz0 hz1
    · exact entry_32_39 z hz0 hz1
    · exact entry_32_40 z hz0 hz1
    · exact entry_32_41 z hz0 hz1
    · exact entry_32_42 z hz0 hz1
    · exact entry_32_43 z hz0 hz1
    · exact entry_32_44 z hz0 hz1
    · exact entry_32_45 z hz0 hz1
    · exact entry_32_46 z hz0 hz1
    · exact entry_32_47 z hz0 hz1

theorem assembled_row_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin 48) (hi : i.val = 9 ∨ i.val = 33) : Q z i j = scale z * Er z i j := by
  rcases hi with hi | hi
  · have he : i = (9 : Fin 48) := Fin.ext hi
    subst i
    fin_cases j
    · exact entry_9_0 z hz0 hz1
    · exact entry_9_1 z hz0 hz1
    · exact entry_9_2 z hz0 hz1
    · exact entry_9_3 z hz0 hz1
    · exact entry_9_4 z hz0 hz1
    · exact entry_9_5 z hz0 hz1
    · exact entry_9_6 z hz0 hz1
    · exact entry_9_7 z hz0 hz1
    · exact entry_9_8 z hz0 hz1
    · exact entry_9_9 z hz0 hz1
    · exact entry_9_10 z hz0 hz1
    · exact entry_9_11 z hz0 hz1
    · exact entry_9_12 z hz0 hz1
    · exact entry_9_13 z hz0 hz1
    · exact entry_9_14 z hz0 hz1
    · exact entry_9_15 z hz0 hz1
    · exact entry_9_16 z hz0 hz1
    · exact entry_9_17 z hz0 hz1
    · exact entry_9_18 z hz0 hz1
    · exact entry_9_19 z hz0 hz1
    · exact entry_9_20 z hz0 hz1
    · exact entry_9_21 z hz0 hz1
    · exact entry_9_22 z hz0 hz1
    · exact entry_9_23 z hz0 hz1
    · exact entry_9_24 z hz0 hz1
    · exact entry_9_25 z hz0 hz1
    · exact entry_9_26 z hz0 hz1
    · exact entry_9_27 z hz0 hz1
    · exact entry_9_28 z hz0 hz1
    · exact entry_9_29 z hz0 hz1
    · exact entry_9_30 z hz0 hz1
    · exact entry_9_31 z hz0 hz1
    · exact entry_9_32 z hz0 hz1
    · exact entry_9_33 z hz0 hz1
    · exact entry_9_34 z hz0 hz1
    · exact entry_9_35 z hz0 hz1
    · exact entry_9_36 z hz0 hz1
    · exact entry_9_37 z hz0 hz1
    · exact entry_9_38 z hz0 hz1
    · exact entry_9_39 z hz0 hz1
    · exact entry_9_40 z hz0 hz1
    · exact entry_9_41 z hz0 hz1
    · exact entry_9_42 z hz0 hz1
    · exact entry_9_43 z hz0 hz1
    · exact entry_9_44 z hz0 hz1
    · exact entry_9_45 z hz0 hz1
    · exact entry_9_46 z hz0 hz1
    · exact entry_9_47 z hz0 hz1
  · have he : i = (33 : Fin 48) := Fin.ext hi
    subst i
    fin_cases j
    · exact entry_33_0 z hz0 hz1
    · exact entry_33_1 z hz0 hz1
    · exact entry_33_2 z hz0 hz1
    · exact entry_33_3 z hz0 hz1
    · exact entry_33_4 z hz0 hz1
    · exact entry_33_5 z hz0 hz1
    · exact entry_33_6 z hz0 hz1
    · exact entry_33_7 z hz0 hz1
    · exact entry_33_8 z hz0 hz1
    · exact entry_33_9 z hz0 hz1
    · exact entry_33_10 z hz0 hz1
    · exact entry_33_11 z hz0 hz1
    · exact entry_33_12 z hz0 hz1
    · exact entry_33_13 z hz0 hz1
    · exact entry_33_14 z hz0 hz1
    · exact entry_33_15 z hz0 hz1
    · exact entry_33_16 z hz0 hz1
    · exact entry_33_17 z hz0 hz1
    · exact entry_33_18 z hz0 hz1
    · exact entry_33_19 z hz0 hz1
    · exact entry_33_20 z hz0 hz1
    · exact entry_33_21 z hz0 hz1
    · exact entry_33_22 z hz0 hz1
    · exact entry_33_23 z hz0 hz1
    · exact entry_33_24 z hz0 hz1
    · exact entry_33_25 z hz0 hz1
    · exact entry_33_26 z hz0 hz1
    · exact entry_33_27 z hz0 hz1
    · exact entry_33_28 z hz0 hz1
    · exact entry_33_29 z hz0 hz1
    · exact entry_33_30 z hz0 hz1
    · exact entry_33_31 z hz0 hz1
    · exact entry_33_32 z hz0 hz1
    · exact entry_33_33 z hz0 hz1
    · exact entry_33_34 z hz0 hz1
    · exact entry_33_35 z hz0 hz1
    · exact entry_33_36 z hz0 hz1
    · exact entry_33_37 z hz0 hz1
    · exact entry_33_38 z hz0 hz1
    · exact entry_33_39 z hz0 hz1
    · exact entry_33_40 z hz0 hz1
    · exact entry_33_41 z hz0 hz1
    · exact entry_33_42 z hz0 hz1
    · exact entry_33_43 z hz0 hz1
    · exact entry_33_44 z hz0 hz1
    · exact entry_33_45 z hz0 hz1
    · exact entry_33_46 z hz0 hz1
    · exact entry_33_47 z hz0 hz1

theorem literal_low074_mode_3_row_08
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 8 ∨ i.val = 32) :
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
  change CPhysLow074Mode3Rows08_09Clearing240.Q z i j = scale z * CPhysLow074Mode3Rows08_09Clearing240.Er z i j
  exact assembled_row_8 z hz0 hz1 i j hi

theorem literal_low074_mode_3_row_09
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 9 ∨ i.val = 33) :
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
  change CPhysLow074Mode3Rows08_09Clearing240.Q z i j = scale z * CPhysLow074Mode3Rows08_09Clearing240.Er z i j
  exact assembled_row_9 z hz0 hz1 i j hi
end CPhysLow074Mode3Rows08_09Clearing240
