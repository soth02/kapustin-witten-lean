import CPhysLow074Mode3Rows12_13PortPrimitives240
import CPhysLow074Mode3Rows12_13PortChart240
import CPhysLow074Mode3Rows12_13PortCertificate240
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows12_13Clearing240
noncomputable def Er (z : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ := fun r c =>
  Fin.addCases
    (fun a => Fin.addCases (fun b => (E (hh z) a b).re) (fun b => -(E (hh z) a b).im) c)
    (fun a => Fin.addCases (fun b => (E (hh z) a b).im) (fun b => (E (hh z) a b).re) c) r
theorem entry_12_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 0 = scale z * Er z 12 0 := by
  rw [Q_12_0]
  change B557.pev [0] z = scale z * (E (hh z) 12 0).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_0, GL_12_0, LL_12_0, C4_12_0, C2_12_0, C1_12_0, C0_12_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 1 = scale z * Er z 12 1 := by
  rw [Q_12_1]
  change B557.pev [0] z = scale z * (E (hh z) 12 1).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_1, GL_12_1, LL_12_1, C4_12_1, C2_12_1, C1_12_1, C0_12_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 2 = scale z * Er z 12 2 := by
  rw [Q_12_2]
  change B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z = scale z * (E (hh z) 12 2).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_2, GL_12_2, LL_12_2, C4_12_2, C2_12_2, C1_12_2, C0_12_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 3 = scale z * Er z 12 3 := by
  rw [Q_12_3]
  change B557.pev [0] z = scale z * (E (hh z) 12 3).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_3, GL_12_3, LL_12_3, C4_12_3, C2_12_3, C1_12_3, C0_12_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 4 = scale z * Er z 12 4 := by
  rw [Q_12_4]
  change B557.pev [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] z = scale z * (E (hh z) 12 4).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_4, GL_12_4, LL_12_4, C4_12_4, C2_12_4, C1_12_4, C0_12_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 5 = scale z * Er z 12 5 := by
  rw [Q_12_5]
  change B557.pev [0] z = scale z * (E (hh z) 12 5).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_5, GL_12_5, LL_12_5, C4_12_5, C2_12_5, C1_12_5, C0_12_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 6 = scale z * Er z 12 6 := by
  rw [Q_12_6]
  change B557.pev [0] z = scale z * (E (hh z) 12 6).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_6, GL_12_6, LL_12_6, C4_12_6, C2_12_6, C1_12_6, C0_12_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 7 = scale z * Er z 12 7 := by
  rw [Q_12_7]
  change B557.pev [0] z = scale z * (E (hh z) 12 7).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_7, GL_12_7, LL_12_7, C4_12_7, C2_12_7, C1_12_7, C0_12_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 8 = scale z * Er z 12 8 := by
  rw [Q_12_8]
  change B557.pev [0] z = scale z * (E (hh z) 12 8).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_8, GL_12_8, LL_12_8, C4_12_8, C2_12_8, C1_12_8, C0_12_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 9 = scale z * Er z 12 9 := by
  rw [Q_12_9]
  change B557.pev [0] z = scale z * (E (hh z) 12 9).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_9, GL_12_9, LL_12_9, C4_12_9, C2_12_9, C1_12_9, C0_12_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 10 = scale z * Er z 12 10 := by
  rw [Q_12_10]
  change B557.pev [0] z = scale z * (E (hh z) 12 10).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_10, GL_12_10, LL_12_10, C4_12_10, C2_12_10, C1_12_10, C0_12_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 11 = scale z * Er z 12 11 := by
  rw [Q_12_11]
  change B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z = scale z * (E (hh z) 12 11).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_11, GL_12_11, LL_12_11, C4_12_11, C2_12_11, C1_12_11, C0_12_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 12 = scale z * Er z 12 12 := by
  rw [Q_12_12]
  change B557.pev [81, 0, 1932, 0, 10468, 0, 1908, 0, -28778, 0, 1908, 0, 10468, 0, 1932, 0, 81] z = scale z * (E (hh z) 12 12).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_12, GL_12_12, LL_12_12, C4_12_12, C2_12_12, C1_12_12, C0_12_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 13 = scale z * Er z 12 13 := by
  rw [Q_12_13]
  change B557.pev [0] z = scale z * (E (hh z) 12 13).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_13, GL_12_13, LL_12_13, C4_12_13, C2_12_13, C1_12_13, C0_12_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 14 = scale z * Er z 12 14 := by
  rw [Q_12_14]
  change B557.pev [0] z = scale z * (E (hh z) 12 14).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_14, GL_12_14, LL_12_14, C4_12_14, C2_12_14, C1_12_14, C0_12_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 15 = scale z * Er z 12 15 := by
  rw [Q_12_15]
  change B557.pev [0] z = scale z * (E (hh z) 12 15).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_15, GL_12_15, LL_12_15, C4_12_15, C2_12_15, C1_12_15, C0_12_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 16 = scale z * Er z 12 16 := by
  rw [Q_12_16]
  change B557.pev [0] z = scale z * (E (hh z) 12 16).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_16, GL_12_16, LL_12_16, C4_12_16, C2_12_16, C1_12_16, C0_12_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 17 = scale z * Er z 12 17 := by
  rw [Q_12_17]
  change B557.pev [0] z = scale z * (E (hh z) 12 17).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_17, GL_12_17, LL_12_17, C4_12_17, C2_12_17, C1_12_17, C0_12_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 18 = scale z * Er z 12 18 := by
  rw [Q_12_18]
  change B557.pev [0] z = scale z * (E (hh z) 12 18).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_18, GL_12_18, LL_12_18, C4_12_18, C2_12_18, C1_12_18, C0_12_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 19 = scale z * Er z 12 19 := by
  rw [Q_12_19]
  change B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z = scale z * (E (hh z) 12 19).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_19, GL_12_19, LL_12_19, C4_12_19, C2_12_19, C1_12_19, C0_12_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 20 = scale z * Er z 12 20 := by
  rw [Q_12_20]
  change B557.pev [0] z = scale z * (E (hh z) 12 20).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_20, GL_12_20, LL_12_20, C4_12_20, C2_12_20, C1_12_20, C0_12_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 21 = scale z * Er z 12 21 := by
  rw [Q_12_21]
  change B557.pev [0] z = scale z * (E (hh z) 12 21).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_21, GL_12_21, LL_12_21, C4_12_21, C2_12_21, C1_12_21, C0_12_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 22 = scale z * Er z 12 22 := by
  rw [Q_12_22]
  change B557.pev [0] z = scale z * (E (hh z) 12 22).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_22, GL_12_22, LL_12_22, C4_12_22, C2_12_22, C1_12_22, C0_12_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 23 = scale z * Er z 12 23 := by
  rw [Q_12_23]
  change B557.pev [0] z = scale z * (E (hh z) 12 23).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_23, GL_12_23, LL_12_23, C4_12_23, C2_12_23, C1_12_23, C0_12_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 24 = scale z * Er z 12 24 := by
  rw [Q_12_24]
  change B557.pev [0] z = scale z * -(E (hh z) 12 0).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_0, L_12_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 25 = scale z * Er z 12 25 := by
  rw [Q_12_25]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * -(E (hh z) 12 1).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_1, L_12_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 26 = scale z * Er z 12 26 := by
  rw [Q_12_26]
  change B557.pev [0] z = scale z * -(E (hh z) 12 2).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_2, L_12_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 27 = scale z * Er z 12 27 := by
  rw [Q_12_27]
  change B557.pev [0] z = scale z * -(E (hh z) 12 3).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_3, L_12_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 28 = scale z * Er z 12 28 := by
  rw [Q_12_28]
  change B557.pev [0] z = scale z * -(E (hh z) 12 4).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_4, L_12_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 29 = scale z * Er z 12 29 := by
  rw [Q_12_29]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * -(E (hh z) 12 5).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_5, L_12_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 30 = scale z * Er z 12 30 := by
  rw [Q_12_30]
  change B557.pev [0] z = scale z * -(E (hh z) 12 6).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_6, L_12_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 31 = scale z * Er z 12 31 := by
  rw [Q_12_31]
  change B557.pev [0] z = scale z * -(E (hh z) 12 7).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_7, L_12_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 32 = scale z * Er z 12 32 := by
  rw [Q_12_32]
  change B557.pev [0] z = scale z * -(E (hh z) 12 8).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_8, L_12_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 33 = scale z * Er z 12 33 := by
  rw [Q_12_33]
  change B557.pev [0] z = scale z * -(E (hh z) 12 9).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_9, L_12_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 34 = scale z * Er z 12 34 := by
  rw [Q_12_34]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * -(E (hh z) 12 10).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_10, L_12_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 35 = scale z * Er z 12 35 := by
  rw [Q_12_35]
  change B557.pev [0] z = scale z * -(E (hh z) 12 11).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_11, L_12_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 36 = scale z * Er z 12 36 := by
  rw [Q_12_36]
  change B557.pev [0] z = scale z * -(E (hh z) 12 12).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_12, L_12_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 37 = scale z * Er z 12 37 := by
  rw [Q_12_37]
  change B557.pev [0] z = scale z * -(E (hh z) 12 13).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_13, L_12_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 38 = scale z * Er z 12 38 := by
  rw [Q_12_38]
  change B557.pev [0] z = scale z * -(E (hh z) 12 14).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_14, L_12_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 39 = scale z * Er z 12 39 := by
  rw [Q_12_39]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * -(E (hh z) 12 15).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_15, L_12_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 40 = scale z * Er z 12 40 := by
  rw [Q_12_40]
  change B557.pev [0] z = scale z * -(E (hh z) 12 16).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_16, L_12_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 41 = scale z * Er z 12 41 := by
  rw [Q_12_41]
  change B557.pev [0] z = scale z * -(E (hh z) 12 17).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_17, L_12_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 42 = scale z * Er z 12 42 := by
  rw [Q_12_42]
  change B557.pev [0] z = scale z * -(E (hh z) 12 18).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_18, L_12_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 43 = scale z * Er z 12 43 := by
  rw [Q_12_43]
  change B557.pev [0] z = scale z * -(E (hh z) 12 19).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_19, L_12_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 44 = scale z * Er z 12 44 := by
  rw [Q_12_44]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * -(E (hh z) 12 20).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_20, L_12_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 45 = scale z * Er z 12 45 := by
  rw [Q_12_45]
  change B557.pev [0] z = scale z * -(E (hh z) 12 21).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_21, L_12_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 46 = scale z * Er z 12 46 := by
  rw [Q_12_46]
  change B557.pev [0] z = scale z * -(E (hh z) 12 22).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_22, L_12_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_12_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 12 47 = scale z * Er z 12 47 := by
  rw [Q_12_47]
  change B557.pev [0] z = scale z * -(E (hh z) 12 23).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_12_23, L_12_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 0 = scale z * Er z 13 0 := by
  rw [Q_13_0]
  change B557.pev [0] z = scale z * (E (hh z) 13 0).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_0, GL_13_0, LL_13_0, C4_13_0, C2_13_0, C1_13_0, C0_13_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 1 = scale z * Er z 13 1 := by
  rw [Q_13_1]
  change B557.pev [0] z = scale z * (E (hh z) 13 1).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_1, GL_13_1, LL_13_1, C4_13_1, C2_13_1, C1_13_1, C0_13_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 2 = scale z * Er z 13 2 := by
  rw [Q_13_2]
  change B557.pev [0] z = scale z * (E (hh z) 13 2).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_2, GL_13_2, LL_13_2, C4_13_2, C2_13_2, C1_13_2, C0_13_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 3 = scale z * Er z 13 3 := by
  rw [Q_13_3]
  change B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z = scale z * (E (hh z) 13 3).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_3, GL_13_3, LL_13_3, C4_13_3, C2_13_3, C1_13_3, C0_13_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 4 = scale z * Er z 13 4 := by
  rw [Q_13_4]
  change B557.pev [0] z = scale z * (E (hh z) 13 4).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_4, GL_13_4, LL_13_4, C4_13_4, C2_13_4, C1_13_4, C0_13_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 5 = scale z * Er z 13 5 := by
  rw [Q_13_5]
  change B557.pev [0] z = scale z * (E (hh z) 13 5).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_5, GL_13_5, LL_13_5, C4_13_5, C2_13_5, C1_13_5, C0_13_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 6 = scale z * Er z 13 6 := by
  rw [Q_13_6]
  change B557.pev [0] z = scale z * (E (hh z) 13 6).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_6, GL_13_6, LL_13_6, C4_13_6, C2_13_6, C1_13_6, C0_13_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 7 = scale z * Er z 13 7 := by
  rw [Q_13_7]
  change B557.pev [0] z = scale z * (E (hh z) 13 7).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_7, GL_13_7, LL_13_7, C4_13_7, C2_13_7, C1_13_7, C0_13_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 8 = scale z * Er z 13 8 := by
  rw [Q_13_8]
  change B557.pev [0] z = scale z * (E (hh z) 13 8).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_8, GL_13_8, LL_13_8, C4_13_8, C2_13_8, C1_13_8, C0_13_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 9 = scale z * Er z 13 9 := by
  rw [Q_13_9]
  change B557.pev [0] z = scale z * (E (hh z) 13 9).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_9, GL_13_9, LL_13_9, C4_13_9, C2_13_9, C1_13_9, C0_13_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 10 = scale z * Er z 13 10 := by
  rw [Q_13_10]
  change B557.pev [0] z = scale z * (E (hh z) 13 10).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_10, GL_13_10, LL_13_10, C4_13_10, C2_13_10, C1_13_10, C0_13_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 11 = scale z * Er z 13 11 := by
  rw [Q_13_11]
  change B557.pev [0] z = scale z * (E (hh z) 13 11).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_11, GL_13_11, LL_13_11, C4_13_11, C2_13_11, C1_13_11, C0_13_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 12 = scale z * Er z 13 12 := by
  rw [Q_13_12]
  change B557.pev [0] z = scale z * (E (hh z) 13 12).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_12, GL_13_12, LL_13_12, C4_13_12, C2_13_12, C1_13_12, C0_13_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 13 = scale z * Er z 13 13 := by
  rw [Q_13_13]
  change B557.pev [81, 0, 3228, 0, 14980, 0, 868, 0, -38314, 0, 868, 0, 14980, 0, 3228, 0, 81] z = scale z * (E (hh z) 13 13).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_13, GL_13_13, LL_13_13, C4_13_13, C2_13_13, C1_13_13, C0_13_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 14 = scale z * Er z 13 14 := by
  rw [Q_13_14]
  change B557.pev [0] z = scale z * (E (hh z) 13 14).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_14, GL_13_14, LL_13_14, C4_13_14, C2_13_14, C1_13_14, C0_13_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 15 = scale z * Er z 13 15 := by
  rw [Q_13_15]
  change B557.pev [0] z = scale z * (E (hh z) 13 15).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_15, GL_13_15, LL_13_15, C4_13_15, C2_13_15, C1_13_15, C0_13_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 16 = scale z * Er z 13 16 := by
  rw [Q_13_16]
  change B557.pev [0] z = scale z * (E (hh z) 13 16).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_16, GL_13_16, LL_13_16, C4_13_16, C2_13_16, C1_13_16, C0_13_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 17 = scale z * Er z 13 17 := by
  rw [Q_13_17]
  change B557.pev [72, 0, -288, 0, 288, 0, 288, 0, -720, 0, 288, 0, 288, 0, -288, 0, 72] z = scale z * (E (hh z) 13 17).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_17, GL_13_17, LL_13_17, C4_13_17, C2_13_17, C1_13_17, C0_13_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 18 = scale z * Er z 13 18 := by
  rw [Q_13_18]
  change B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z = scale z * (E (hh z) 13 18).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_18, GL_13_18, LL_13_18, C4_13_18, C2_13_18, C1_13_18, C0_13_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 19 = scale z * Er z 13 19 := by
  rw [Q_13_19]
  change B557.pev [0] z = scale z * (E (hh z) 13 19).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_19, GL_13_19, LL_13_19, C4_13_19, C2_13_19, C1_13_19, C0_13_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 20 = scale z * Er z 13 20 := by
  rw [Q_13_20]
  change B557.pev [0] z = scale z * (E (hh z) 13 20).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_20, GL_13_20, LL_13_20, C4_13_20, C2_13_20, C1_13_20, C0_13_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 21 = scale z * Er z 13 21 := by
  rw [Q_13_21]
  change B557.pev [0] z = scale z * (E (hh z) 13 21).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_21, GL_13_21, LL_13_21, C4_13_21, C2_13_21, C1_13_21, C0_13_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 22 = scale z * Er z 13 22 := by
  rw [Q_13_22]
  change B557.pev [0] z = scale z * (E (hh z) 13 22).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_22, GL_13_22, LL_13_22, C4_13_22, C2_13_22, C1_13_22, C0_13_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 23 = scale z * Er z 13 23 := by
  rw [Q_13_23]
  change B557.pev [0] z = scale z * (E (hh z) 13 23).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_23, GL_13_23, LL_13_23, C4_13_23, C2_13_23, C1_13_23, C0_13_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 24 = scale z * Er z 13 24 := by
  rw [Q_13_24]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * -(E (hh z) 13 0).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_0, L_13_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 25 = scale z * Er z 13 25 := by
  rw [Q_13_25]
  change B557.pev [0] z = scale z * -(E (hh z) 13 1).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_1, L_13_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 26 = scale z * Er z 13 26 := by
  rw [Q_13_26]
  change B557.pev [0] z = scale z * -(E (hh z) 13 2).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_2, L_13_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 27 = scale z * Er z 13 27 := by
  rw [Q_13_27]
  change B557.pev [0] z = scale z * -(E (hh z) 13 3).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_3, L_13_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 28 = scale z * Er z 13 28 := by
  rw [Q_13_28]
  change B557.pev [0] z = scale z * -(E (hh z) 13 4).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_4, L_13_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 29 = scale z * Er z 13 29 := by
  rw [Q_13_29]
  change B557.pev [0] z = scale z * -(E (hh z) 13 5).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_5, L_13_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 30 = scale z * Er z 13 30 := by
  rw [Q_13_30]
  change B557.pev [0] z = scale z * -(E (hh z) 13 6).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_6, L_13_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 31 = scale z * Er z 13 31 := by
  rw [Q_13_31]
  change B557.pev [0] z = scale z * -(E (hh z) 13 7).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_7, L_13_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 32 = scale z * Er z 13 32 := by
  rw [Q_13_32]
  change B557.pev [0] z = scale z * -(E (hh z) 13 8).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_8, L_13_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 33 = scale z * Er z 13 33 := by
  rw [Q_13_33]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * -(E (hh z) 13 9).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_9, L_13_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 34 = scale z * Er z 13 34 := by
  rw [Q_13_34]
  change B557.pev [0] z = scale z * -(E (hh z) 13 10).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_10, L_13_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 35 = scale z * Er z 13 35 := by
  rw [Q_13_35]
  change B557.pev [0] z = scale z * -(E (hh z) 13 11).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_11, L_13_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 36 = scale z * Er z 13 36 := by
  rw [Q_13_36]
  change B557.pev [0] z = scale z * -(E (hh z) 13 12).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_12, L_13_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 37 = scale z * Er z 13 37 := by
  rw [Q_13_37]
  change B557.pev [0] z = scale z * -(E (hh z) 13 13).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_13, L_13_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 38 = scale z * Er z 13 38 := by
  rw [Q_13_38]
  change B557.pev [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] z = scale z * -(E (hh z) 13 14).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_14, L_13_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 39 = scale z * Er z 13 39 := by
  rw [Q_13_39]
  change B557.pev [0] z = scale z * -(E (hh z) 13 15).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_15, L_13_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 40 = scale z * Er z 13 40 := by
  rw [Q_13_40]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * -(E (hh z) 13 16).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_16, L_13_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 41 = scale z * Er z 13 41 := by
  rw [Q_13_41]
  change B557.pev [0] z = scale z * -(E (hh z) 13 17).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_17, L_13_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 42 = scale z * Er z 13 42 := by
  rw [Q_13_42]
  change B557.pev [0] z = scale z * -(E (hh z) 13 18).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_18, L_13_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 43 = scale z * Er z 13 43 := by
  rw [Q_13_43]
  change B557.pev [0] z = scale z * -(E (hh z) 13 19).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_19, L_13_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 44 = scale z * Er z 13 44 := by
  rw [Q_13_44]
  change B557.pev [0] z = scale z * -(E (hh z) 13 20).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_20, L_13_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 45 = scale z * Er z 13 45 := by
  rw [Q_13_45]
  change B557.pev [0] z = scale z * -(E (hh z) 13 21).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_21, L_13_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 46 = scale z * Er z 13 46 := by
  rw [Q_13_46]
  change B557.pev [0] z = scale z * -(E (hh z) 13 22).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_22, L_13_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_13_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 13 47 = scale z * Er z 13 47 := by
  rw [Q_13_47]
  change B557.pev [0] z = scale z * -(E (hh z) 13 23).im
  rw [mul_neg]
  rw [cleared_im z hz0 hz1]
  rw [G_13_23, L_13_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 0 = scale z * Er z 36 0 := by
  rw [Q_36_0]
  change B557.pev [0] z = scale z * (E (hh z) 12 0).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_0, L_12_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 1 = scale z * Er z 36 1 := by
  rw [Q_36_1]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 12 1).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_1, L_12_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 2 = scale z * Er z 36 2 := by
  rw [Q_36_2]
  change B557.pev [0] z = scale z * (E (hh z) 12 2).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_2, L_12_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 3 = scale z * Er z 36 3 := by
  rw [Q_36_3]
  change B557.pev [0] z = scale z * (E (hh z) 12 3).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_3, L_12_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 4 = scale z * Er z 36 4 := by
  rw [Q_36_4]
  change B557.pev [0] z = scale z * (E (hh z) 12 4).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_4, L_12_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 5 = scale z * Er z 36 5 := by
  rw [Q_36_5]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 12 5).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_5, L_12_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 6 = scale z * Er z 36 6 := by
  rw [Q_36_6]
  change B557.pev [0] z = scale z * (E (hh z) 12 6).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_6, L_12_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 7 = scale z * Er z 36 7 := by
  rw [Q_36_7]
  change B557.pev [0] z = scale z * (E (hh z) 12 7).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_7, L_12_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 8 = scale z * Er z 36 8 := by
  rw [Q_36_8]
  change B557.pev [0] z = scale z * (E (hh z) 12 8).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_8, L_12_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 9 = scale z * Er z 36 9 := by
  rw [Q_36_9]
  change B557.pev [0] z = scale z * (E (hh z) 12 9).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_9, L_12_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 10 = scale z * Er z 36 10 := by
  rw [Q_36_10]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 12 10).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_10, L_12_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 11 = scale z * Er z 36 11 := by
  rw [Q_36_11]
  change B557.pev [0] z = scale z * (E (hh z) 12 11).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_11, L_12_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 12 = scale z * Er z 36 12 := by
  rw [Q_36_12]
  change B557.pev [0] z = scale z * (E (hh z) 12 12).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_12, L_12_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 13 = scale z * Er z 36 13 := by
  rw [Q_36_13]
  change B557.pev [0] z = scale z * (E (hh z) 12 13).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_13, L_12_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 14 = scale z * Er z 36 14 := by
  rw [Q_36_14]
  change B557.pev [0] z = scale z * (E (hh z) 12 14).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_14, L_12_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 15 = scale z * Er z 36 15 := by
  rw [Q_36_15]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 12 15).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_15, L_12_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 16 = scale z * Er z 36 16 := by
  rw [Q_36_16]
  change B557.pev [0] z = scale z * (E (hh z) 12 16).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_16, L_12_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 17 = scale z * Er z 36 17 := by
  rw [Q_36_17]
  change B557.pev [0] z = scale z * (E (hh z) 12 17).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_17, L_12_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 18 = scale z * Er z 36 18 := by
  rw [Q_36_18]
  change B557.pev [0] z = scale z * (E (hh z) 12 18).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_18, L_12_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 19 = scale z * Er z 36 19 := by
  rw [Q_36_19]
  change B557.pev [0] z = scale z * (E (hh z) 12 19).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_19, L_12_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 20 = scale z * Er z 36 20 := by
  rw [Q_36_20]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 12 20).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_20, L_12_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 21 = scale z * Er z 36 21 := by
  rw [Q_36_21]
  change B557.pev [0] z = scale z * (E (hh z) 12 21).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_21, L_12_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 22 = scale z * Er z 36 22 := by
  rw [Q_36_22]
  change B557.pev [0] z = scale z * (E (hh z) 12 22).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_22, L_12_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 23 = scale z * Er z 36 23 := by
  rw [Q_36_23]
  change B557.pev [0] z = scale z * (E (hh z) 12 23).im
  rw [cleared_im z hz0 hz1]
  rw [G_12_23, L_12_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 24 = scale z * Er z 36 24 := by
  rw [Q_36_24]
  change B557.pev [0] z = scale z * (E (hh z) 12 0).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_0, GL_12_0, LL_12_0, C4_12_0, C2_12_0, C1_12_0, C0_12_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 25 = scale z * Er z 36 25 := by
  rw [Q_36_25]
  change B557.pev [0] z = scale z * (E (hh z) 12 1).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_1, GL_12_1, LL_12_1, C4_12_1, C2_12_1, C1_12_1, C0_12_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 26 = scale z * Er z 36 26 := by
  rw [Q_36_26]
  change B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z = scale z * (E (hh z) 12 2).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_2, GL_12_2, LL_12_2, C4_12_2, C2_12_2, C1_12_2, C0_12_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 27 = scale z * Er z 36 27 := by
  rw [Q_36_27]
  change B557.pev [0] z = scale z * (E (hh z) 12 3).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_3, GL_12_3, LL_12_3, C4_12_3, C2_12_3, C1_12_3, C0_12_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 28 = scale z * Er z 36 28 := by
  rw [Q_36_28]
  change B557.pev [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] z = scale z * (E (hh z) 12 4).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_4, GL_12_4, LL_12_4, C4_12_4, C2_12_4, C1_12_4, C0_12_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 29 = scale z * Er z 36 29 := by
  rw [Q_36_29]
  change B557.pev [0] z = scale z * (E (hh z) 12 5).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_5, GL_12_5, LL_12_5, C4_12_5, C2_12_5, C1_12_5, C0_12_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 30 = scale z * Er z 36 30 := by
  rw [Q_36_30]
  change B557.pev [0] z = scale z * (E (hh z) 12 6).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_6, GL_12_6, LL_12_6, C4_12_6, C2_12_6, C1_12_6, C0_12_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 31 = scale z * Er z 36 31 := by
  rw [Q_36_31]
  change B557.pev [0] z = scale z * (E (hh z) 12 7).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_7, GL_12_7, LL_12_7, C4_12_7, C2_12_7, C1_12_7, C0_12_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 32 = scale z * Er z 36 32 := by
  rw [Q_36_32]
  change B557.pev [0] z = scale z * (E (hh z) 12 8).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_8, GL_12_8, LL_12_8, C4_12_8, C2_12_8, C1_12_8, C0_12_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 33 = scale z * Er z 36 33 := by
  rw [Q_36_33]
  change B557.pev [0] z = scale z * (E (hh z) 12 9).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_9, GL_12_9, LL_12_9, C4_12_9, C2_12_9, C1_12_9, C0_12_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 34 = scale z * Er z 36 34 := by
  rw [Q_36_34]
  change B557.pev [0] z = scale z * (E (hh z) 12 10).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_10, GL_12_10, LL_12_10, C4_12_10, C2_12_10, C1_12_10, C0_12_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 35 = scale z * Er z 36 35 := by
  rw [Q_36_35]
  change B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z = scale z * (E (hh z) 12 11).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_11, GL_12_11, LL_12_11, C4_12_11, C2_12_11, C1_12_11, C0_12_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 36 = scale z * Er z 36 36 := by
  rw [Q_36_36]
  change B557.pev [81, 0, 1932, 0, 10468, 0, 1908, 0, -28778, 0, 1908, 0, 10468, 0, 1932, 0, 81] z = scale z * (E (hh z) 12 12).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_12, GL_12_12, LL_12_12, C4_12_12, C2_12_12, C1_12_12, C0_12_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 37 = scale z * Er z 36 37 := by
  rw [Q_36_37]
  change B557.pev [0] z = scale z * (E (hh z) 12 13).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_13, GL_12_13, LL_12_13, C4_12_13, C2_12_13, C1_12_13, C0_12_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 38 = scale z * Er z 36 38 := by
  rw [Q_36_38]
  change B557.pev [0] z = scale z * (E (hh z) 12 14).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_14, GL_12_14, LL_12_14, C4_12_14, C2_12_14, C1_12_14, C0_12_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 39 = scale z * Er z 36 39 := by
  rw [Q_36_39]
  change B557.pev [0] z = scale z * (E (hh z) 12 15).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_15, GL_12_15, LL_12_15, C4_12_15, C2_12_15, C1_12_15, C0_12_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 40 = scale z * Er z 36 40 := by
  rw [Q_36_40]
  change B557.pev [0] z = scale z * (E (hh z) 12 16).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_16, GL_12_16, LL_12_16, C4_12_16, C2_12_16, C1_12_16, C0_12_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 41 = scale z * Er z 36 41 := by
  rw [Q_36_41]
  change B557.pev [0] z = scale z * (E (hh z) 12 17).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_17, GL_12_17, LL_12_17, C4_12_17, C2_12_17, C1_12_17, C0_12_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 42 = scale z * Er z 36 42 := by
  rw [Q_36_42]
  change B557.pev [0] z = scale z * (E (hh z) 12 18).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_18, GL_12_18, LL_12_18, C4_12_18, C2_12_18, C1_12_18, C0_12_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 43 = scale z * Er z 36 43 := by
  rw [Q_36_43]
  change B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z = scale z * (E (hh z) 12 19).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_19, GL_12_19, LL_12_19, C4_12_19, C2_12_19, C1_12_19, C0_12_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 44 = scale z * Er z 36 44 := by
  rw [Q_36_44]
  change B557.pev [0] z = scale z * (E (hh z) 12 20).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_20, GL_12_20, LL_12_20, C4_12_20, C2_12_20, C1_12_20, C0_12_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 45 = scale z * Er z 36 45 := by
  rw [Q_36_45]
  change B557.pev [0] z = scale z * (E (hh z) 12 21).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_21, GL_12_21, LL_12_21, C4_12_21, C2_12_21, C1_12_21, C0_12_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 46 = scale z * Er z 36 46 := by
  rw [Q_36_46]
  change B557.pev [0] z = scale z * (E (hh z) 12 22).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_22, GL_12_22, LL_12_22, C4_12_22, C2_12_22, C1_12_22, C0_12_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_36_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 36 47 = scale z * Er z 36 47 := by
  rw [Q_36_47]
  change B557.pev [0] z = scale z * (E (hh z) 12 23).re
  rw [cleared_re z hz0 hz1]
  rw [GG_12_23, GL_12_23, LL_12_23, C4_12_23, C2_12_23, C1_12_23, C0_12_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 0 = scale z * Er z 37 0 := by
  rw [Q_37_0]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 13 0).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_0, L_13_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 1 = scale z * Er z 37 1 := by
  rw [Q_37_1]
  change B557.pev [0] z = scale z * (E (hh z) 13 1).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_1, L_13_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 2 = scale z * Er z 37 2 := by
  rw [Q_37_2]
  change B557.pev [0] z = scale z * (E (hh z) 13 2).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_2, L_13_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 3 = scale z * Er z 37 3 := by
  rw [Q_37_3]
  change B557.pev [0] z = scale z * (E (hh z) 13 3).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_3, L_13_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 4 = scale z * Er z 37 4 := by
  rw [Q_37_4]
  change B557.pev [0] z = scale z * (E (hh z) 13 4).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_4, L_13_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 5 = scale z * Er z 37 5 := by
  rw [Q_37_5]
  change B557.pev [0] z = scale z * (E (hh z) 13 5).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_5, L_13_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 6 = scale z * Er z 37 6 := by
  rw [Q_37_6]
  change B557.pev [0] z = scale z * (E (hh z) 13 6).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_6, L_13_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 7 = scale z * Er z 37 7 := by
  rw [Q_37_7]
  change B557.pev [0] z = scale z * (E (hh z) 13 7).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_7, L_13_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 8 = scale z * Er z 37 8 := by
  rw [Q_37_8]
  change B557.pev [0] z = scale z * (E (hh z) 13 8).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_8, L_13_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 9 = scale z * Er z 37 9 := by
  rw [Q_37_9]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 13 9).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_9, L_13_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 10 = scale z * Er z 37 10 := by
  rw [Q_37_10]
  change B557.pev [0] z = scale z * (E (hh z) 13 10).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_10, L_13_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 11 = scale z * Er z 37 11 := by
  rw [Q_37_11]
  change B557.pev [0] z = scale z * (E (hh z) 13 11).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_11, L_13_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 12 = scale z * Er z 37 12 := by
  rw [Q_37_12]
  change B557.pev [0] z = scale z * (E (hh z) 13 12).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_12, L_13_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 13 = scale z * Er z 37 13 := by
  rw [Q_37_13]
  change B557.pev [0] z = scale z * (E (hh z) 13 13).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_13, L_13_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 14 = scale z * Er z 37 14 := by
  rw [Q_37_14]
  change B557.pev [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] z = scale z * (E (hh z) 13 14).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_14, L_13_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 15 = scale z * Er z 37 15 := by
  rw [Q_37_15]
  change B557.pev [0] z = scale z * (E (hh z) 13 15).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_15, L_13_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 16 = scale z * Er z 37 16 := by
  rw [Q_37_16]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = scale z * (E (hh z) 13 16).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_16, L_13_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 17 = scale z * Er z 37 17 := by
  rw [Q_37_17]
  change B557.pev [0] z = scale z * (E (hh z) 13 17).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_17, L_13_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 18 = scale z * Er z 37 18 := by
  rw [Q_37_18]
  change B557.pev [0] z = scale z * (E (hh z) 13 18).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_18, L_13_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 19 = scale z * Er z 37 19 := by
  rw [Q_37_19]
  change B557.pev [0] z = scale z * (E (hh z) 13 19).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_19, L_13_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 20 = scale z * Er z 37 20 := by
  rw [Q_37_20]
  change B557.pev [0] z = scale z * (E (hh z) 13 20).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_20, L_13_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 21 = scale z * Er z 37 21 := by
  rw [Q_37_21]
  change B557.pev [0] z = scale z * (E (hh z) 13 21).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_21, L_13_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 22 = scale z * Er z 37 22 := by
  rw [Q_37_22]
  change B557.pev [0] z = scale z * (E (hh z) 13 22).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_22, L_13_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 23 = scale z * Er z 37 23 := by
  rw [Q_37_23]
  change B557.pev [0] z = scale z * (E (hh z) 13 23).im
  rw [cleared_im z hz0 hz1]
  rw [G_13_23, L_13_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 24 = scale z * Er z 37 24 := by
  rw [Q_37_24]
  change B557.pev [0] z = scale z * (E (hh z) 13 0).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_0, GL_13_0, LL_13_0, C4_13_0, C2_13_0, C1_13_0, C0_13_0]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 25 = scale z * Er z 37 25 := by
  rw [Q_37_25]
  change B557.pev [0] z = scale z * (E (hh z) 13 1).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_1, GL_13_1, LL_13_1, C4_13_1, C2_13_1, C1_13_1, C0_13_1]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 26 = scale z * Er z 37 26 := by
  rw [Q_37_26]
  change B557.pev [0] z = scale z * (E (hh z) 13 2).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_2, GL_13_2, LL_13_2, C4_13_2, C2_13_2, C1_13_2, C0_13_2]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 27 = scale z * Er z 37 27 := by
  rw [Q_37_27]
  change B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z = scale z * (E (hh z) 13 3).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_3, GL_13_3, LL_13_3, C4_13_3, C2_13_3, C1_13_3, C0_13_3]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 28 = scale z * Er z 37 28 := by
  rw [Q_37_28]
  change B557.pev [0] z = scale z * (E (hh z) 13 4).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_4, GL_13_4, LL_13_4, C4_13_4, C2_13_4, C1_13_4, C0_13_4]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 29 = scale z * Er z 37 29 := by
  rw [Q_37_29]
  change B557.pev [0] z = scale z * (E (hh z) 13 5).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_5, GL_13_5, LL_13_5, C4_13_5, C2_13_5, C1_13_5, C0_13_5]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 30 = scale z * Er z 37 30 := by
  rw [Q_37_30]
  change B557.pev [0] z = scale z * (E (hh z) 13 6).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_6, GL_13_6, LL_13_6, C4_13_6, C2_13_6, C1_13_6, C0_13_6]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 31 = scale z * Er z 37 31 := by
  rw [Q_37_31]
  change B557.pev [0] z = scale z * (E (hh z) 13 7).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_7, GL_13_7, LL_13_7, C4_13_7, C2_13_7, C1_13_7, C0_13_7]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 32 = scale z * Er z 37 32 := by
  rw [Q_37_32]
  change B557.pev [0] z = scale z * (E (hh z) 13 8).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_8, GL_13_8, LL_13_8, C4_13_8, C2_13_8, C1_13_8, C0_13_8]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 33 = scale z * Er z 37 33 := by
  rw [Q_37_33]
  change B557.pev [0] z = scale z * (E (hh z) 13 9).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_9, GL_13_9, LL_13_9, C4_13_9, C2_13_9, C1_13_9, C0_13_9]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 34 = scale z * Er z 37 34 := by
  rw [Q_37_34]
  change B557.pev [0] z = scale z * (E (hh z) 13 10).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_10, GL_13_10, LL_13_10, C4_13_10, C2_13_10, C1_13_10, C0_13_10]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 35 = scale z * Er z 37 35 := by
  rw [Q_37_35]
  change B557.pev [0] z = scale z * (E (hh z) 13 11).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_11, GL_13_11, LL_13_11, C4_13_11, C2_13_11, C1_13_11, C0_13_11]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 36 = scale z * Er z 37 36 := by
  rw [Q_37_36]
  change B557.pev [0] z = scale z * (E (hh z) 13 12).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_12, GL_13_12, LL_13_12, C4_13_12, C2_13_12, C1_13_12, C0_13_12]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 37 = scale z * Er z 37 37 := by
  rw [Q_37_37]
  change B557.pev [81, 0, 3228, 0, 14980, 0, 868, 0, -38314, 0, 868, 0, 14980, 0, 3228, 0, 81] z = scale z * (E (hh z) 13 13).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_13, GL_13_13, LL_13_13, C4_13_13, C2_13_13, C1_13_13, C0_13_13]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 38 = scale z * Er z 37 38 := by
  rw [Q_37_38]
  change B557.pev [0] z = scale z * (E (hh z) 13 14).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_14, GL_13_14, LL_13_14, C4_13_14, C2_13_14, C1_13_14, C0_13_14]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 39 = scale z * Er z 37 39 := by
  rw [Q_37_39]
  change B557.pev [0] z = scale z * (E (hh z) 13 15).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_15, GL_13_15, LL_13_15, C4_13_15, C2_13_15, C1_13_15, C0_13_15]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 40 = scale z * Er z 37 40 := by
  rw [Q_37_40]
  change B557.pev [0] z = scale z * (E (hh z) 13 16).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_16, GL_13_16, LL_13_16, C4_13_16, C2_13_16, C1_13_16, C0_13_16]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 41 = scale z * Er z 37 41 := by
  rw [Q_37_41]
  change B557.pev [72, 0, -288, 0, 288, 0, 288, 0, -720, 0, 288, 0, 288, 0, -288, 0, 72] z = scale z * (E (hh z) 13 17).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_17, GL_13_17, LL_13_17, C4_13_17, C2_13_17, C1_13_17, C0_13_17]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 42 = scale z * Er z 37 42 := by
  rw [Q_37_42]
  change B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z = scale z * (E (hh z) 13 18).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_18, GL_13_18, LL_13_18, C4_13_18, C2_13_18, C1_13_18, C0_13_18]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 43 = scale z * Er z 37 43 := by
  rw [Q_37_43]
  change B557.pev [0] z = scale z * (E (hh z) 13 19).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_19, GL_13_19, LL_13_19, C4_13_19, C2_13_19, C1_13_19, C0_13_19]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 44 = scale z * Er z 37 44 := by
  rw [Q_37_44]
  change B557.pev [0] z = scale z * (E (hh z) 13 20).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_20, GL_13_20, LL_13_20, C4_13_20, C2_13_20, C1_13_20, C0_13_20]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 45 = scale z * Er z 37 45 := by
  rw [Q_37_45]
  change B557.pev [0] z = scale z * (E (hh z) 13 21).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_21, GL_13_21, LL_13_21, C4_13_21, C2_13_21, C1_13_21, C0_13_21]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 46 = scale z * Er z 37 46 := by
  rw [Q_37_46]
  change B557.pev [0] z = scale z * (E (hh z) 13 22).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_22, GL_13_22, LL_13_22, C4_13_22, C2_13_22, C1_13_22, C0_13_22]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem entry_37_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 37 47 = scale z * Er z 37 47 := by
  rw [Q_37_47]
  change B557.pev [0] z = scale z * (E (hh z) 13 23).re
  rw [cleared_re z hz0 hz1]
  rw [GG_13_23, GL_13_23, LL_13_23, C4_13_23, C2_13_23, C1_13_23, C0_13_23]
  norm_num [B557.pev, Matrix.one_apply] <;> (try simp +decide) <;> ring
theorem assembled_row_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin 48) (hi : i.val = 12 ∨ i.val = 36) : Q z i j = scale z * Er z i j := by
  rcases hi with hi | hi
  · have ei : i = 12 := Fin.ext (by simpa using hi)
    subst i
    fin_cases j
    · exact entry_12_0 z hz0 hz1
    · exact entry_12_1 z hz0 hz1
    · exact entry_12_2 z hz0 hz1
    · exact entry_12_3 z hz0 hz1
    · exact entry_12_4 z hz0 hz1
    · exact entry_12_5 z hz0 hz1
    · exact entry_12_6 z hz0 hz1
    · exact entry_12_7 z hz0 hz1
    · exact entry_12_8 z hz0 hz1
    · exact entry_12_9 z hz0 hz1
    · exact entry_12_10 z hz0 hz1
    · exact entry_12_11 z hz0 hz1
    · exact entry_12_12 z hz0 hz1
    · exact entry_12_13 z hz0 hz1
    · exact entry_12_14 z hz0 hz1
    · exact entry_12_15 z hz0 hz1
    · exact entry_12_16 z hz0 hz1
    · exact entry_12_17 z hz0 hz1
    · exact entry_12_18 z hz0 hz1
    · exact entry_12_19 z hz0 hz1
    · exact entry_12_20 z hz0 hz1
    · exact entry_12_21 z hz0 hz1
    · exact entry_12_22 z hz0 hz1
    · exact entry_12_23 z hz0 hz1
    · exact entry_12_24 z hz0 hz1
    · exact entry_12_25 z hz0 hz1
    · exact entry_12_26 z hz0 hz1
    · exact entry_12_27 z hz0 hz1
    · exact entry_12_28 z hz0 hz1
    · exact entry_12_29 z hz0 hz1
    · exact entry_12_30 z hz0 hz1
    · exact entry_12_31 z hz0 hz1
    · exact entry_12_32 z hz0 hz1
    · exact entry_12_33 z hz0 hz1
    · exact entry_12_34 z hz0 hz1
    · exact entry_12_35 z hz0 hz1
    · exact entry_12_36 z hz0 hz1
    · exact entry_12_37 z hz0 hz1
    · exact entry_12_38 z hz0 hz1
    · exact entry_12_39 z hz0 hz1
    · exact entry_12_40 z hz0 hz1
    · exact entry_12_41 z hz0 hz1
    · exact entry_12_42 z hz0 hz1
    · exact entry_12_43 z hz0 hz1
    · exact entry_12_44 z hz0 hz1
    · exact entry_12_45 z hz0 hz1
    · exact entry_12_46 z hz0 hz1
    · exact entry_12_47 z hz0 hz1
  · have ei : i = 36 := Fin.ext (by simpa using hi)
    subst i
    fin_cases j
    · exact entry_36_0 z hz0 hz1
    · exact entry_36_1 z hz0 hz1
    · exact entry_36_2 z hz0 hz1
    · exact entry_36_3 z hz0 hz1
    · exact entry_36_4 z hz0 hz1
    · exact entry_36_5 z hz0 hz1
    · exact entry_36_6 z hz0 hz1
    · exact entry_36_7 z hz0 hz1
    · exact entry_36_8 z hz0 hz1
    · exact entry_36_9 z hz0 hz1
    · exact entry_36_10 z hz0 hz1
    · exact entry_36_11 z hz0 hz1
    · exact entry_36_12 z hz0 hz1
    · exact entry_36_13 z hz0 hz1
    · exact entry_36_14 z hz0 hz1
    · exact entry_36_15 z hz0 hz1
    · exact entry_36_16 z hz0 hz1
    · exact entry_36_17 z hz0 hz1
    · exact entry_36_18 z hz0 hz1
    · exact entry_36_19 z hz0 hz1
    · exact entry_36_20 z hz0 hz1
    · exact entry_36_21 z hz0 hz1
    · exact entry_36_22 z hz0 hz1
    · exact entry_36_23 z hz0 hz1
    · exact entry_36_24 z hz0 hz1
    · exact entry_36_25 z hz0 hz1
    · exact entry_36_26 z hz0 hz1
    · exact entry_36_27 z hz0 hz1
    · exact entry_36_28 z hz0 hz1
    · exact entry_36_29 z hz0 hz1
    · exact entry_36_30 z hz0 hz1
    · exact entry_36_31 z hz0 hz1
    · exact entry_36_32 z hz0 hz1
    · exact entry_36_33 z hz0 hz1
    · exact entry_36_34 z hz0 hz1
    · exact entry_36_35 z hz0 hz1
    · exact entry_36_36 z hz0 hz1
    · exact entry_36_37 z hz0 hz1
    · exact entry_36_38 z hz0 hz1
    · exact entry_36_39 z hz0 hz1
    · exact entry_36_40 z hz0 hz1
    · exact entry_36_41 z hz0 hz1
    · exact entry_36_42 z hz0 hz1
    · exact entry_36_43 z hz0 hz1
    · exact entry_36_44 z hz0 hz1
    · exact entry_36_45 z hz0 hz1
    · exact entry_36_46 z hz0 hz1
    · exact entry_36_47 z hz0 hz1
theorem assembled_row_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin 48) (hi : i.val = 13 ∨ i.val = 37) : Q z i j = scale z * Er z i j := by
  rcases hi with hi | hi
  · have ei : i = 13 := Fin.ext (by simpa using hi)
    subst i
    fin_cases j
    · exact entry_13_0 z hz0 hz1
    · exact entry_13_1 z hz0 hz1
    · exact entry_13_2 z hz0 hz1
    · exact entry_13_3 z hz0 hz1
    · exact entry_13_4 z hz0 hz1
    · exact entry_13_5 z hz0 hz1
    · exact entry_13_6 z hz0 hz1
    · exact entry_13_7 z hz0 hz1
    · exact entry_13_8 z hz0 hz1
    · exact entry_13_9 z hz0 hz1
    · exact entry_13_10 z hz0 hz1
    · exact entry_13_11 z hz0 hz1
    · exact entry_13_12 z hz0 hz1
    · exact entry_13_13 z hz0 hz1
    · exact entry_13_14 z hz0 hz1
    · exact entry_13_15 z hz0 hz1
    · exact entry_13_16 z hz0 hz1
    · exact entry_13_17 z hz0 hz1
    · exact entry_13_18 z hz0 hz1
    · exact entry_13_19 z hz0 hz1
    · exact entry_13_20 z hz0 hz1
    · exact entry_13_21 z hz0 hz1
    · exact entry_13_22 z hz0 hz1
    · exact entry_13_23 z hz0 hz1
    · exact entry_13_24 z hz0 hz1
    · exact entry_13_25 z hz0 hz1
    · exact entry_13_26 z hz0 hz1
    · exact entry_13_27 z hz0 hz1
    · exact entry_13_28 z hz0 hz1
    · exact entry_13_29 z hz0 hz1
    · exact entry_13_30 z hz0 hz1
    · exact entry_13_31 z hz0 hz1
    · exact entry_13_32 z hz0 hz1
    · exact entry_13_33 z hz0 hz1
    · exact entry_13_34 z hz0 hz1
    · exact entry_13_35 z hz0 hz1
    · exact entry_13_36 z hz0 hz1
    · exact entry_13_37 z hz0 hz1
    · exact entry_13_38 z hz0 hz1
    · exact entry_13_39 z hz0 hz1
    · exact entry_13_40 z hz0 hz1
    · exact entry_13_41 z hz0 hz1
    · exact entry_13_42 z hz0 hz1
    · exact entry_13_43 z hz0 hz1
    · exact entry_13_44 z hz0 hz1
    · exact entry_13_45 z hz0 hz1
    · exact entry_13_46 z hz0 hz1
    · exact entry_13_47 z hz0 hz1
  · have ei : i = 37 := Fin.ext (by simpa using hi)
    subst i
    fin_cases j
    · exact entry_37_0 z hz0 hz1
    · exact entry_37_1 z hz0 hz1
    · exact entry_37_2 z hz0 hz1
    · exact entry_37_3 z hz0 hz1
    · exact entry_37_4 z hz0 hz1
    · exact entry_37_5 z hz0 hz1
    · exact entry_37_6 z hz0 hz1
    · exact entry_37_7 z hz0 hz1
    · exact entry_37_8 z hz0 hz1
    · exact entry_37_9 z hz0 hz1
    · exact entry_37_10 z hz0 hz1
    · exact entry_37_11 z hz0 hz1
    · exact entry_37_12 z hz0 hz1
    · exact entry_37_13 z hz0 hz1
    · exact entry_37_14 z hz0 hz1
    · exact entry_37_15 z hz0 hz1
    · exact entry_37_16 z hz0 hz1
    · exact entry_37_17 z hz0 hz1
    · exact entry_37_18 z hz0 hz1
    · exact entry_37_19 z hz0 hz1
    · exact entry_37_20 z hz0 hz1
    · exact entry_37_21 z hz0 hz1
    · exact entry_37_22 z hz0 hz1
    · exact entry_37_23 z hz0 hz1
    · exact entry_37_24 z hz0 hz1
    · exact entry_37_25 z hz0 hz1
    · exact entry_37_26 z hz0 hz1
    · exact entry_37_27 z hz0 hz1
    · exact entry_37_28 z hz0 hz1
    · exact entry_37_29 z hz0 hz1
    · exact entry_37_30 z hz0 hz1
    · exact entry_37_31 z hz0 hz1
    · exact entry_37_32 z hz0 hz1
    · exact entry_37_33 z hz0 hz1
    · exact entry_37_34 z hz0 hz1
    · exact entry_37_35 z hz0 hz1
    · exact entry_37_36 z hz0 hz1
    · exact entry_37_37 z hz0 hz1
    · exact entry_37_38 z hz0 hz1
    · exact entry_37_39 z hz0 hz1
    · exact entry_37_40 z hz0 hz1
    · exact entry_37_41 z hz0 hz1
    · exact entry_37_42 z hz0 hz1
    · exact entry_37_43 z hz0 hz1
    · exact entry_37_44 z hz0 hz1
    · exact entry_37_45 z hz0 hz1
    · exact entry_37_46 z hz0 hz1
    · exact entry_37_47 z hz0 hz1
theorem literal_low074_mode_3_row_12
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 12 ∨ i.val = 36) :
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
  change CPhysLow074Mode3Rows12_13Clearing240.Q z i j = scale z * CPhysLow074Mode3Rows12_13Clearing240.Er z i j
  exact assembled_row_12 z hz0 hz1 i j hi

theorem literal_low074_mode_3_row_13
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 13 ∨ i.val = 37) :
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
  change CPhysLow074Mode3Rows12_13Clearing240.Q z i j = scale z * CPhysLow074Mode3Rows12_13Clearing240.Er z i j
  exact assembled_row_13 z hz0 hz1 i j hi
end CPhysLow074Mode3Rows12_13Clearing240
