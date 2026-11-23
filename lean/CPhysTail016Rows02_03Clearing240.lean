import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import K016Cert
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysTail016Rows02_03Clearing240
namespace Row02
open CPhysOutputHermitianSymmetries134 (lift)

/-! Rows 2 and 26 of the realified literal residual against B016.Q016.
Row 26 = natAdd 24 2 reads the same complex row R4 2. Sparse rows are proved from the
literal signed matrices; the meridian numerator row uses the accepted NWF normal form. -/

noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT

theorem mul_row {A B : Mat24} {i : Fin 24} {f : Fin 24 → ℝ}
    (hA : ∀ k, A i k = f k) (j : Fin 24) : (A * B) i j = ∑ k, f k * B k j := by
  rw [Matrix.mul_apply]
  simp only [hA]

theorem x_r2 : ∀ j : Fin 24, X 2 j = (if j = 11 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_r2 : ∀ j : Fin 24, Y 2 j = (if j = 20 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_r11 : ∀ j : Fin 24, Y 11 j = (if j = 5 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r1 : ∀ j : Fin 24, L 1 j = (if j = 2 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r2 : ∀ j : Fin 24, L 2 j = (if j = 1 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r5 : ∀ j : Fin 24, L 5 j = (if j = 4 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r15 : ∀ j : Fin 24, L 15 j = 0 := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r20 : ∀ j : Fin 24, L 20 j = (if j = 19 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r2 : ∀ j : Fin 24, Tx 2 j = (if j = 21 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r4 : ∀ j : Fin 24, Tx 4 j = (if j = 21 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r11 : ∀ j : Fin 24, Tx 11 j = (if j = 12 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r19 : ∀ j : Fin 24, Tx 19 j = (if j = 12 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r20 : ∀ j : Fin 24, Tx 20 j = (if j = 15 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r21 : ∀ j : Fin 24, Tx 21 j = (if j = 2 then (-1 : ℝ) else 0) + (if j = 4 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r2 : ∀ j : Fin 24, Tt 2 j = (if j = 4 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r4 : ∀ j : Fin 24, Tt 4 j = (if j = 2 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r11 : ∀ j : Fin 24, Tt 11 j = (if j = 19 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r21 : ∀ j : Fin 24, Tt 21 j = 0 := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_c2 : ∀ j : Fin 24, L j 2 = (if j = 1 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r2 : ∀ j : Fin 24, (Tx + Tt) 2 j = (if j = 4 then (1 : ℝ) else 0) + (if j = 21 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r2, tt_r2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r4 : ∀ j : Fin 24, (Tx + Tt) 4 j = (if j = 2 then (1 : ℝ) else 0) + (if j = 21 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r4, tt_r4]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r21 : ∀ j : Fin 24, (Tx + Tt) 21 j = (if j = 2 then (-1 : ℝ) else 0) + (if j = 4 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r21, tt_r21]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_tt_r2 : ∀ j : Fin 24, ((Tx + Tt) * (Tx + Tt)) 2 j = (if j = 2 then (2 : ℝ) else 0) + (if j = 4 then (-1 : ℝ) else 0) + (if j = 21 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r2]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, x_r2, y_r2, y_r11, l_r1, l_r2, l_r5, l_r15, l_r20, tx_r2, tx_r4, tx_r11, tx_r19, tx_r20, tx_r21, tt_r2, tt_r4, tt_r11, tt_r21, t_r2, t_r4, t_r21]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem ttt_r2 : ∀ j : Fin 24, ((Tx + Tt) * Tt) 2 j = (if j = 2 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r2]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, x_r2, y_r2, y_r11, l_r1, l_r2, l_r5, l_r15, l_r20, tx_r2, tx_r4, tx_r11, tx_r19, tx_r20, tx_r21, tt_r2, tt_r4, tt_r11, tt_r21, t_r2, t_r4, t_r21, tt_tt_r2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem ttT_r2 : ∀ j : Fin 24, (Tt * (Tx + Tt)) 2 j = (if j = 2 then (1 : ℝ) else 0) + (if j = 21 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r2]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, x_r2, y_r2, y_r11, l_r1, l_r2, l_r5, l_r15, l_r20, tx_r2, tx_r4, tx_r11, tx_r19, tx_r20, tx_r21, tt_r2, tt_r4, tt_r11, tt_r21, t_r2, t_r4, t_r21, tt_tt_r2, ttt_r2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem yl_r2 : ∀ j : Fin 24, (Y * L) 2 j = (if j = 19 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r2]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, x_r2, y_r2, y_r11, l_r1, l_r2, l_r5, l_r15, l_r20, tx_r2, tx_r4, tx_r11, tx_r19, tx_r20, tx_r21, tt_r2, tt_r4, tt_r11, tt_r21, t_r2, t_r4, t_r21, tt_tt_r2, ttt_r2, ttT_r2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem xtx_r2 : ∀ j : Fin 24, (X * Tx) 2 j = (if j = 12 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r2]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, x_r2, y_r2, y_r11, l_r1, l_r2, l_r5, l_r15, l_r20, tx_r2, tx_r4, tx_r11, tx_r19, tx_r20, tx_r21, tt_r2, tt_r4, tt_r11, tt_r21, t_r2, t_r4, t_r21, tt_tt_r2, ttt_r2, ttT_r2, yl_r2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem xtt_r2 : ∀ j : Fin 24, (X * Tt) 2 j = (if j = 19 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r2]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, x_r2, y_r2, y_r11, l_r1, l_r2, l_r5, l_r15, l_r20, tx_r2, tx_r4, tx_r11, tx_r19, tx_r20, tx_r21, tt_r2, tt_r4, tt_r11, tt_r21, t_r2, t_r4, t_r21, tt_tt_r2, ttt_r2, ttT_r2, yl_r2, xtx_r2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem ltx_r20 : ∀ j : Fin 24, (L * Tx) 20 j = (if j = 12 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row l_r20]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, x_r2, y_r2, y_r11, l_r1, l_r2, l_r5, l_r15, l_r20, tx_r2, tx_r4, tx_r11, tx_r19, tx_r20, tx_r21, tt_r2, tt_r4, tt_r11, tt_r21, t_r2, t_r4, t_r21, tt_tt_r2, ttt_r2, ttT_r2, yl_r2, xtx_r2, xtt_r2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem txl_r20 : ∀ j : Fin 24, (Tx * L) 20 j = 0 := by
  intro j
  rw [mul_row tx_r20]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, x_r2, y_r2, y_r11, l_r1, l_r2, l_r5, l_r15, l_r20, tx_r2, tx_r4, tx_r11, tx_r19, tx_r20, tx_r21, tt_r2, tt_r4, tt_r11, tt_r21, t_r2, t_r4, t_r21, tt_tt_r2, ttt_r2, ttT_r2, yl_r2, xtx_r2, xtt_r2, ltx_r20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem xy_r2 : ∀ j : Fin 24, (X * Y) 2 j = (if j = 5 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r2]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, x_r2, y_r2, y_r11, l_r1, l_r2, l_r5, l_r15, l_r20, tx_r2, tx_r4, tx_r11, tx_r19, tx_r20, tx_r21, tt_r2, tt_r4, tt_r11, tt_r21, t_r2, t_r4, t_r21, tt_tt_r2, ttt_r2, ttT_r2, yl_r2, xtx_r2, xtt_r2, ltx_r20, txl_r20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem xyl_r2 : ∀ j : Fin 24, (X * Y * L) 2 j = (if j = 4 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row xy_r2]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, x_r2, y_r2, y_r11, l_r1, l_r2, l_r5, l_r15, l_r20, tx_r2, tx_r4, tx_r11, tx_r19, tx_r20, tx_r21, tt_r2, tt_r4, tt_r11, tt_r21, t_r2, t_r4, t_r21, tt_tt_r2, ttt_r2, ttT_r2, yl_r2, xtx_r2, xtt_r2, ltx_r20, txl_r20, xy_r2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt2_r2 : ∀ j : Fin 24, (Tt * Tt) 2 j = (if j = 2 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r2]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, x_r2, y_r2, y_r11, l_r1, l_r2, l_r5, l_r15, l_r20, tx_r2, tx_r4, tx_r11, tx_r19, tx_r20, tx_r21, tt_r2, tt_r4, tt_r11, tt_r21, t_r2, t_r4, t_r21, tt_tt_r2, ttt_r2, ttT_r2, yl_r2, xtx_r2, xtt_r2, ltx_r20, txl_r20, xy_r2, xyl_r2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem com_r20 : ∀ j : Fin 24, (L * Tx - Tx * L) 20 j = (if j = 12 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.sub_apply, ltx_r20, txl_r20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem ycom_r2 : ∀ j : Fin 24, (Y * (L * Tx - Tx * L)) 2 j = (if j = 12 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r2]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, com_r20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]


theorem nwf (h r : ℝ) : ZPN209.litN h r =
    r ^ 4 • ((Tx + Tt) + (Tx + Tt) * (Tx + Tt)) +
    (r ^ 2 * h ^ 2) • ((4 : ℝ) • Tx + (4 : ℝ) • ((Tx + Tt) * Tt + Tt * (Tx + Tt))) +
    (r * h ^ 3) • ((-(16 / 3 : ℝ)) • (Y * L) + (8 / 3 : ℝ) • (X * Tx) -
      (16 / 3 : ℝ) • (X * Tt) + (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))) +
    h ^ 4 • ((16 / 3 : ℝ) • Tt - (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)) :=
  CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r

theorem n_r2 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 2 j =
    (if j = 2 then 2 * r ^ 4 + 8 * r ^ 2 * h ^ 2 + 16 * h ^ 4 else 0) +
    (if j = 4 then 32 / 3 * h ^ 4 else 0) +
    (if j = 12 then 16 / 3 * r * h ^ 3 else 0) +
    (if j = 19 then 32 / 3 * r * h ^ 3 else 0) := by
  rw [nwf]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    x_r2, y_r2, y_r11, l_r1, l_r2, l_r5, l_r15, l_r20, tx_r2, tx_r4, tx_r11, tx_r19, tx_r20, tx_r21, tt_r2, tt_r4, tt_r11, tt_r21, t_r2, t_r4, t_r21, tt_tt_r2, ttt_r2, ttT_r2, yl_r2, xtx_r2, xtt_r2, ltx_r20, txl_r20, xy_r2, xyl_r2, tt2_r2, com_r20, ycom_r2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem j0 : ∀ m : Fin 8, KWCPhys363.j 0 m = 0 := by
  intro m
  fin_cases m
  exacts [KWCPhysFrame007.j_entry0_0, KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry0_2,
    KWCPhysFrame007.j_entry0_3, KWCPhysFrame007.j_entry0_4, KWCPhysFrame007.j_entry0_5,
    KWCPhysFrame007.j_entry0_6, KWCPhysFrame007.j_entry0_7]

theorem g_eq_l (i : Fin 24) (hi : slot i = 0) (k : Fin 24) : G i k = L i k := by
  simp only [G, Matrix.add_apply, kr, hi, j0, zero_mul, zero_add]

theorem slot1 : slot (1 : Fin 24) = 0 := Fin.ext rfl
theorem slot2 : slot (2 : Fin 24) = 0 := Fin.ext rfl

theorem g_c2 (k : Fin 24) : G k 2 = -L 2 k := by
  have hs := congrArg (fun A : Mat24 => A 2 k) KWCPhysFrame007.G_skew
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hs
  rw [hs, g_eq_l 2 slot2]

noncomputable def mode (b : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  ((4 : ℂ) * Complex.I) • 1 + lift (G + b • L)

theorem mode_r2 (b : ℝ) (j : Fin 24) : mode b 2 j =
    (if j = 2 then 4 * Complex.I else 0) + (if j = 1 then ((1 + b : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_eq_l 2 slot2, l_r2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_r1 (b : ℝ) (j : Fin 24) : mode b 1 j =
    (if j = 1 then 4 * Complex.I else 0) + (if j = 2 then ((-(1 + b) : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_eq_l 1 slot1, l_r1]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_c2 (b : ℝ) (k : Fin 24) : mode b k 2 =
    (if k = 2 then 4 * Complex.I else 0) + (if k = 1 then ((-(1 + b) : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_c2, l_r2, l_c2]
  fin_cases k <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_r2 (b : ℝ) (j : Fin 24) :
    ((mode b).conjTranspose * mode b) 2 j =
      (if j = 2 then ((16 + (1 + b) ^ 2 : ℝ) : ℂ) else 0) +
      (if j = 1 then ((-(8 * (1 + b)) : ℝ) : ℂ) * Complex.I else 0) := by
  have hs : ((mode b).conjTranspose * mode b) 2 j =
      star (4 * Complex.I) * mode b 2 j + star (((-(1 + b) : ℝ) : ℂ)) * mode b 1 j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_c2, star_add,
      apply_ite (star : ℂ → ℂ), star_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hs, mode_r2, mode_r1]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, sq] <;> ring

noncomputable def residual (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) •
    ((mode (a h)).conjTranspose * mode (a h) -
      (1 / 16 : ℂ) • ((mode 0).conjTranspose * mode 0)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) • 1

noncomputable def dg (h : ℝ) : ℝ :=
  (p h)⁻¹ * (16 + (1 + a h) ^ 2 - 17 / 16) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * (2 * (s h) ^ 4 + 8 * (s h) ^ 2 * h ^ 2 + 16 * h ^ 4) +
  (1 / (16 * h ^ 2) + 39 / 64)
noncomputable def ei (h : ℝ) : ℝ := (p h)⁻¹ * (-(8 * (1 + a h)) + 1 / 2)
noncomputable def c4 (h : ℝ) : ℝ := (h ^ 2 * (q h) ^ 2)⁻¹ * (32 / 3 * h ^ 4)
noncomputable def c12 (h : ℝ) : ℝ := (h ^ 2 * (q h) ^ 2)⁻¹ * (16 / 3 * s h * h ^ 3)
noncomputable def c19 (h : ℝ) : ℝ := (h ^ 2 * (q h) ^ 2)⁻¹ * (32 / 3 * s h * h ^ 3)

theorem residual_r2 (h : ℝ) (j : Fin 24) : residual h 2 j =
    (if j = 2 then (dg h : ℂ) else 0) + (if j = 1 then (ei h : ℂ) * Complex.I else 0) +
    (if j = 4 then (c4 h : ℂ) else 0) + (if j = 12 then (c12 h : ℂ) else 0) +
    (if j = 19 then (c19 h : ℂ) else 0) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_r2, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r2, Matrix.one_apply]
  by_cases e2 : j = 2
  · subst e2
    simp only [if_true, if_neg (show ¬ (((2 : Fin 24)) = 1) by decide), if_neg (show ¬ (((2 : Fin 24)) = 4) by decide), if_neg (show ¬ (((2 : Fin 24)) = 12) by decide), if_neg (show ¬ (((2 : Fin 24)) = 19) by decide), if_neg (show ¬ (((1 : Fin 24)) = 2) by decide), if_neg (show ¬ (((1 : Fin 24)) = 4) by decide), if_neg (show ¬ (((1 : Fin 24)) = 12) by decide), if_neg (show ¬ (((1 : Fin 24)) = 19) by decide), if_neg (show ¬ (((4 : Fin 24)) = 2) by decide), if_neg (show ¬ (((4 : Fin 24)) = 1) by decide), if_neg (show ¬ (((4 : Fin 24)) = 12) by decide), if_neg (show ¬ (((4 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 2) by decide), if_neg (show ¬ (((12 : Fin 24)) = 1) by decide), if_neg (show ¬ (((12 : Fin 24)) = 4) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((19 : Fin 24)) = 2) by decide), if_neg (show ¬ (((19 : Fin 24)) = 1) by decide), if_neg (show ¬ (((19 : Fin 24)) = 4) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide)]
    simp only [dg]; push_cast; ring
  by_cases e1 : j = 1
  · subst e1
    simp only [if_true, if_neg (show ¬ (((2 : Fin 24)) = 1) by decide), if_neg (show ¬ (((2 : Fin 24)) = 4) by decide), if_neg (show ¬ (((2 : Fin 24)) = 12) by decide), if_neg (show ¬ (((2 : Fin 24)) = 19) by decide), if_neg (show ¬ (((1 : Fin 24)) = 2) by decide), if_neg (show ¬ (((1 : Fin 24)) = 4) by decide), if_neg (show ¬ (((1 : Fin 24)) = 12) by decide), if_neg (show ¬ (((1 : Fin 24)) = 19) by decide), if_neg (show ¬ (((4 : Fin 24)) = 2) by decide), if_neg (show ¬ (((4 : Fin 24)) = 1) by decide), if_neg (show ¬ (((4 : Fin 24)) = 12) by decide), if_neg (show ¬ (((4 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 2) by decide), if_neg (show ¬ (((12 : Fin 24)) = 1) by decide), if_neg (show ¬ (((12 : Fin 24)) = 4) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((19 : Fin 24)) = 2) by decide), if_neg (show ¬ (((19 : Fin 24)) = 1) by decide), if_neg (show ¬ (((19 : Fin 24)) = 4) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide)]
    simp only [ei]; push_cast; ring
  by_cases e4 : j = 4
  · subst e4
    simp only [if_true, if_neg (show ¬ (((2 : Fin 24)) = 1) by decide), if_neg (show ¬ (((2 : Fin 24)) = 4) by decide), if_neg (show ¬ (((2 : Fin 24)) = 12) by decide), if_neg (show ¬ (((2 : Fin 24)) = 19) by decide), if_neg (show ¬ (((1 : Fin 24)) = 2) by decide), if_neg (show ¬ (((1 : Fin 24)) = 4) by decide), if_neg (show ¬ (((1 : Fin 24)) = 12) by decide), if_neg (show ¬ (((1 : Fin 24)) = 19) by decide), if_neg (show ¬ (((4 : Fin 24)) = 2) by decide), if_neg (show ¬ (((4 : Fin 24)) = 1) by decide), if_neg (show ¬ (((4 : Fin 24)) = 12) by decide), if_neg (show ¬ (((4 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 2) by decide), if_neg (show ¬ (((12 : Fin 24)) = 1) by decide), if_neg (show ¬ (((12 : Fin 24)) = 4) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((19 : Fin 24)) = 2) by decide), if_neg (show ¬ (((19 : Fin 24)) = 1) by decide), if_neg (show ¬ (((19 : Fin 24)) = 4) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide)]
    simp only [c4]; push_cast; ring
  by_cases e12 : j = 12
  · subst e12
    simp only [if_true, if_neg (show ¬ (((2 : Fin 24)) = 1) by decide), if_neg (show ¬ (((2 : Fin 24)) = 4) by decide), if_neg (show ¬ (((2 : Fin 24)) = 12) by decide), if_neg (show ¬ (((2 : Fin 24)) = 19) by decide), if_neg (show ¬ (((1 : Fin 24)) = 2) by decide), if_neg (show ¬ (((1 : Fin 24)) = 4) by decide), if_neg (show ¬ (((1 : Fin 24)) = 12) by decide), if_neg (show ¬ (((1 : Fin 24)) = 19) by decide), if_neg (show ¬ (((4 : Fin 24)) = 2) by decide), if_neg (show ¬ (((4 : Fin 24)) = 1) by decide), if_neg (show ¬ (((4 : Fin 24)) = 12) by decide), if_neg (show ¬ (((4 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 2) by decide), if_neg (show ¬ (((12 : Fin 24)) = 1) by decide), if_neg (show ¬ (((12 : Fin 24)) = 4) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((19 : Fin 24)) = 2) by decide), if_neg (show ¬ (((19 : Fin 24)) = 1) by decide), if_neg (show ¬ (((19 : Fin 24)) = 4) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide)]
    simp only [c12]; push_cast; ring
  by_cases e19 : j = 19
  · subst e19
    simp only [if_true, if_neg (show ¬ (((2 : Fin 24)) = 1) by decide), if_neg (show ¬ (((2 : Fin 24)) = 4) by decide), if_neg (show ¬ (((2 : Fin 24)) = 12) by decide), if_neg (show ¬ (((2 : Fin 24)) = 19) by decide), if_neg (show ¬ (((1 : Fin 24)) = 2) by decide), if_neg (show ¬ (((1 : Fin 24)) = 4) by decide), if_neg (show ¬ (((1 : Fin 24)) = 12) by decide), if_neg (show ¬ (((1 : Fin 24)) = 19) by decide), if_neg (show ¬ (((4 : Fin 24)) = 2) by decide), if_neg (show ¬ (((4 : Fin 24)) = 1) by decide), if_neg (show ¬ (((4 : Fin 24)) = 12) by decide), if_neg (show ¬ (((4 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 2) by decide), if_neg (show ¬ (((12 : Fin 24)) = 1) by decide), if_neg (show ¬ (((12 : Fin 24)) = 4) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((19 : Fin 24)) = 2) by decide), if_neg (show ¬ (((19 : Fin 24)) = 1) by decide), if_neg (show ¬ (((19 : Fin 24)) = 4) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide)]
    simp only [c19]; push_cast; ring
  simp only [e2, e1, e4, e12, e19, Ne.symm e2, if_false]
  push_cast; ring

noncomputable def realification (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun r c => Fin.addCases
    (fun a => Fin.addCases (fun b => (residual h a b).re)
      (fun b => -(residual h a b).im) c)
    (fun a => Fin.addCases (fun b => (residual h a b).im)
      (fun b => (residual h a b).re) c) r

theorem real_r2 (h : ℝ) (j : Fin (24+24)) : realification h 2 j =
    if j = 2 then dg h else if j = 4 then c4 h else if j = 11 then 0 else if j = 12 then c12 h else
    if j = 19 then c19 h else if j = 25 then -ei h else if j = 29 then 0 else if j = 34 then 0 else
    if j = 39 then 0 else if j = 44 then 0 else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 2 b).re)
    (fun b : Fin 24 => -(residual h 2 b).im) j = _
  fin_cases j <;> norm_num [realification, residual_r2, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

theorem real_r26 (h : ℝ) (j : Fin (24+24)) : realification h 26 j =
    if j = 1 then ei h else if j = 5 then 0 else if j = 10 then 0 else if j = 15 then 0 else
    if j = 20 then 0 else if j = 26 then dg h else if j = 28 then c4 h else if j = 35 then 0 else
    if j = 36 then c12 h else if j = 43 then c19 h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 2 b).im)
    (fun b : Fin 24 => (residual h 2 b).re) j = _
  fin_cases j <;> norm_num [realification, residual_r2, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

noncomputable def qd (z : ℝ) : ℝ := (297)*z^0 + (13047)*z^2 + (97810)*z^4 + (248697)*z^6 + (324778)*z^8 + (248697)*z^10 + (97810)*z^12 + (13047)*z^14 + (297)*z^16
noncomputable def q4 (z : ℝ) : ℝ := (24576)*z^4 + (-49152)*z^8 + (24576)*z^12
noncomputable def q12 (z : ℝ) : ℝ := (6144)*z^3 + (-6144)*z^5 + (-12288)*z^7 + (12288)*z^9 + (6144)*z^11 + (-6144)*z^13
noncomputable def q19 (z : ℝ) : ℝ := (12288)*z^3 + (-12288)*z^5 + (-24576)*z^7 + (24576)*z^9 + (12288)*z^11 + (-12288)*z^13
noncomputable def q1 (z : ℝ) : ℝ := (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14
noncomputable def q25 (z : ℝ) : ℝ := (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14

theorem q_list2 : ∀ j : Fin (24+24), B557.pget B016.Q016 2 j.val =
    if j = 2 then [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] else if j = 4 then [0, 0, 0, 0, 24576, 0, 0, 0, -49152, 0, 0, 0, 24576, 0, 0, 0, 0] else if j = 11 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 12 then [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] else if j = 19 then [0, 0, 0, 12288, 0, -12288, 0, -24576, 0, 24576, 0, 12288, 0, -12288, 0, 0, 0] else if j = 25 then [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] else if j = 29 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 34 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 39 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 44 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else [] := by
  decide +kernel

theorem q_list26 : ∀ j : Fin (24+24), B557.pget B016.Q016 26 j.val =
    if j = 1 then [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] else if j = 5 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 10 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 15 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 20 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 26 then [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] else if j = 28 then [0, 0, 0, 0, 24576, 0, 0, 0, -49152, 0, 0, 0, 24576, 0, 0, 0, 0] else if j = 35 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 36 then [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] else if j = 43 then [0, 0, 0, 12288, 0, -12288, 0, -24576, 0, 24576, 0, 12288, 0, -12288, 0, 0, 0] else [] := by
  decide +kernel

theorem pev_l0 (z : ℝ) : B557.pev [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] z = (297)*z^0 + (13047)*z^2 + (97810)*z^4 + (248697)*z^6 + (324778)*z^8 + (248697)*z^10 + (97810)*z^12 + (13047)*z^14 + (297)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l1 (z : ℝ) : B557.pev [0, 0, 0, 0, 24576, 0, 0, 0, -49152, 0, 0, 0, 24576, 0, 0, 0, 0] z = (24576)*z^4 + (-49152)*z^8 + (24576)*z^12 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l2 (z : ℝ) : B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l3 (z : ℝ) : B557.pev [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] z = (6144)*z^3 + (-6144)*z^5 + (-12288)*z^7 + (12288)*z^9 + (6144)*z^11 + (-6144)*z^13 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l4 (z : ℝ) : B557.pev [0, 0, 0, 12288, 0, -12288, 0, -24576, 0, 24576, 0, 12288, 0, -12288, 0, 0, 0] z = (12288)*z^3 + (-12288)*z^5 + (-24576)*z^7 + (24576)*z^9 + (12288)*z^11 + (-12288)*z^13 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l5 (z : ℝ) : B557.pev [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] z = (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l6 (z : ℝ) : B557.pev [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] z = (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem q_row2 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 2 j.val) z =
    if j = 2 then ((297)*z^0 + (13047)*z^2 + (97810)*z^4 + (248697)*z^6 + (324778)*z^8 + (248697)*z^10 + (97810)*z^12 + (13047)*z^14 + (297)*z^16) else if j = 4 then ((24576)*z^4 + (-49152)*z^8 + (24576)*z^12) else if j = 11 then (0) else if j = 12 then ((6144)*z^3 + (-6144)*z^5 + (-12288)*z^7 + (12288)*z^9 + (6144)*z^11 + (-6144)*z^13) else if j = 19 then ((12288)*z^3 + (-12288)*z^5 + (-24576)*z^7 + (24576)*z^9 + (12288)*z^11 + (-12288)*z^13) else if j = 25 then ((-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14) else if j = 29 then (0) else if j = 34 then (0) else if j = 39 then (0) else if j = 44 then (0) else 0 := by
  rw [q_list2]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, pev_l5, pev_l6, B557.pev_nil]

theorem q_row26 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 26 j.val) z =
    if j = 1 then ((4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14) else if j = 5 then (0) else if j = 10 then (0) else if j = 15 then (0) else if j = 20 then (0) else if j = 26 then ((297)*z^0 + (13047)*z^2 + (97810)*z^4 + (248697)*z^6 + (324778)*z^8 + (248697)*z^10 + (97810)*z^12 + (13047)*z^14 + (297)*z^16) else if j = 28 then ((24576)*z^4 + (-49152)*z^8 + (24576)*z^12) else if j = 35 then (0) else if j = 36 then ((6144)*z^3 + (-6144)*z^5 + (-12288)*z^7 + (12288)*z^9 + (6144)*z^11 + (-6144)*z^13) else if j = 43 then ((12288)*z^3 + (-12288)*z^5 + (-24576)*z^7 + (24576)*z^9 + (12288)*z^11 + (-12288)*z^13) else 0 := by
  rw [q_list26]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, pev_l5, pev_l6, B557.pev_nil]

noncomputable def scale (z : ℝ) : ℝ := 64 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2

/-- Strict half-angle chart, proved here from the literal p, s, q, a. -/
theorem chart (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    p (2 * z / (1 + z ^ 2)) = ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 ∧
    s (2 * z / (1 + z ^ 2)) = (1 - z ^ 2) / (1 + z ^ 2) ∧
    q (2 * z / (1 + z ^ 2)) = (3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2) := by
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hp : p (2 * z / (1 + z ^ 2)) = ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 := by
    unfold p; field_simp; ring
  refine ⟨hp, ?_, ?_⟩
  · unfold s; rw [hp]
    apply Real.sqrt_sq
    have hb : 0 ≤ 1 - z ^ 2 := by nlinarith
    positivity
  · unfold q; field_simp; ring

theorem clear_all (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    scale z * dg h = qd z ∧ scale z * c4 h = q4 z ∧ scale z * c12 h = q12 z ∧
    scale z * c19 h = q19 z ∧ scale z * (-ei h) = q25 z ∧ scale z * ei h = q1 z := by
  intro h
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  have ha : a h = -2 * ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 /
      ((3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2)) := by
    simp only [a, h, hp, hq]
  simp only [dg, ei, c4, c12, c19, ha, hp, hs, hq, h, scale, qd, q4, q12, q19, q25, q1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem rows_reduced (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin (24 + 24))
    (hi : i.val = 2 ∨ i.val = 26) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2 * z / (1 + z ^ 2)) i j := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := clear_all z hz0 hz1
  rcases hi with hi | hi
  · have he : i = (2 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 2 j.val) z = _
    rw [q_row2, real_r2]
    simp only [mul_ite, mul_zero, e1, e2, e3, e4, e5, qd, q4, q12, q19, q25]
  · have he : i = (26 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 26 j.val) z = _
    rw [q_row26, real_r26]
    simp only [mul_ite, mul_zero, e1, e2, e3, e4, e6, qd, q4, q12, q19, q1]

end Row02

section Port02
open Row02
theorem literal_tail016_row_02
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 2 ∨ i.val = 26) :
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let F4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let J4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift G;
    let R4 : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) •
        (F4.conjTranspose * F4 -
          (1 / 16 : ℂ) • (J4.conjTranspose * J4)) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) •
        (1 : Matrix (Fin 24) (Fin 24) ℂ);
    let Ar : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases
          (fun b => (R4 a b).re) (fun b => -(R4 a b).im) c)
        (fun a => Fin.addCases
          (fun b => (R4 a b).im) (fun b => (R4 a b).re) c) r;
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      (64 * z ^ 2 * (1 - z ^ 2) ^ 2 *
        (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Ar i j := by
  intro h F4 J4 R4 Ar
  have hR : R4 = Row02.residual h := by
    simp only [R4, F4, J4, Row02.residual, Row02.mode, zero_smul, add_zero]
  have hA : Ar = Row02.realification h := by
    simp only [Ar, hR]
    rfl
  rw [hA]
  exact Row02.rows_reduced z hz0 hz1 i j hi
end Port02

namespace Row03
open CPhysOutputHermitianSymmetries134 (lift)

/-- Local spellings of the literal tangential factors (definitionally the NWF/ZPN209 ones). -/
noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT

theorem sum24 {α : Type*} [AddCommMonoid α] (f : Fin 24 → α) : (∑ i, f i) = f 0+ f 1+ f 2+ f 3+ f 4+ f 5+ f 6+ f 7+ f 8+ f 9+ f 10+ f 11+ f 12+ f 13+ f 14+ f 15+ f 16+ f 17+ f 18+ f 19+ f 20+ f 21+ f 22+ f 23 := by
  simp [add_assoc, Fin.sum_univ_succ]

theorem x_row3 (j : Fin 24) : X 3 j = (if j = 18 then (1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_mul_row3 (B : Mat24) (j : Fin 24) :
    (X * B) 3 j = B 18 j := by
  simp [Matrix.mul_apply, x_row3, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row3 (j : Fin 24) : Y 3 j = (if j = 9 then (-1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.Y_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabYR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row3 (B : Mat24) (j : Fin 24) :
    (Y * B) 3 j = -B 9 j := by
  simp [Matrix.mul_apply, y_row3, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row18 (j : Fin 24) : Y 18 j = (if j = 0 then (1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.Y_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabYR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row18 (B : Mat24) (j : Fin 24) :
    (Y * B) 18 j = B 0 j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp [y_row18]
  · intro b _ hb
    simp [y_row18, hb]
  · simp

theorem tx_row3 (j : Fin 24) : Tx 3 j = (if j = 8 then (1 : ℝ) else 0) + (if j = 22 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row3 (B : Mat24) (j : Fin 24) :
    (Tx * B) 3 j = B 8 j + -B 22 j := by
  simp [Matrix.mul_apply, tx_row3, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row8 (j : Fin 24) : Tx 8 j = (if j = 3 then (1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row8 (B : Mat24) (j : Fin 24) :
    (Tx * B) 8 j = B 3 j := by
  simp [Matrix.mul_apply, tx_row8, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row9 (j : Fin 24) : Tx 9 j = (if j = 14 then (1 : ℝ) else 0) + (if j = 16 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row9 (B : Mat24) (j : Fin 24) :
    (Tx * B) 9 j = B 14 j + -B 16 j := by
  simp [Matrix.mul_apply, tx_row9, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row18 (j : Fin 24) : Tx 18 j = (if j = 13 then (1 : ℝ) else 0) + (if j = 17 then (1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row18 (B : Mat24) (j : Fin 24) :
    (Tx * B) 18 j = B 13 j + B 17 j := by
  simp [Matrix.mul_apply, tx_row18, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row22 (j : Fin 24) : Tx 22 j = (if j = 3 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row22 (B : Mat24) (j : Fin 24) :
    (Tx * B) 22 j = -B 3 j := by
  simp [Matrix.mul_apply, tx_row22, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row3 (j : Fin 24) : Tt 3 j = 0 := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row03]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row3 (B : Mat24) (j : Fin 24) :
    (Tt * B) 3 j = 0 := by
  simp [Matrix.mul_apply, tt_row3, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row8 (j : Fin 24) : Tt 8 j = (if j = 22 then (1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row08]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row8 (B : Mat24) (j : Fin 24) :
    (Tt * B) 8 j = B 22 j := by
  simp [Matrix.mul_apply, tt_row8, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row9 (j : Fin 24) : Tt 9 j = 0 := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row09]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row9 (B : Mat24) (j : Fin 24) :
    (Tt * B) 9 j = 0 := by
  simp [Matrix.mul_apply, tt_row9, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row18 (j : Fin 24) : Tt 18 j = 0 := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row18]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row18 (B : Mat24) (j : Fin 24) :
    (Tt * B) 18 j = 0 := by
  simp [Matrix.mul_apply, tt_row18, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row22 (j : Fin 24) : Tt 22 j = (if j = 8 then (1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row22]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row22 (B : Mat24) (j : Fin 24) :
    (Tt * B) 22 j = B 8 j := by
  simp [Matrix.mul_apply, tt_row22, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row0 (j : Fin 24) : L 0 j = 0 := by
  change L ⟨0, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_0]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row0 (B : Mat24) (j : Fin 24) :
    (L * B) 0 j = 0 := by
  simp [Matrix.mul_apply, l_row0, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row9 (j : Fin 24) : L 9 j = 0 := by
  change L ⟨9, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_9]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row9 (B : Mat24) (j : Fin 24) :
    (L * B) 9 j = 0 := by
  simp [Matrix.mul_apply, l_row9, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row14 (j : Fin 24) : L 14 j = (if j = 13 then (1 : ℝ) else 0) := by
  change L ⟨14, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_14]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row14 (B : Mat24) (j : Fin 24) :
    (L * B) 14 j = B 13 j := by
  simp [Matrix.mul_apply, l_row14, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row16 (j : Fin 24) : L 16 j = (if j = 17 then (-1 : ℝ) else 0) := by
  change L ⟨16, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_16]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row16 (B : Mat24) (j : Fin 24) :
    (L * B) 16 j = -B 17 j := by
  simp [Matrix.mul_apply, l_row16, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]


/-- Row 3 of the literal litN at independent (h,r), read off the accepted NWF normal form
(`CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form`), whose let-telescope is
ascribed to the local spellings `Tx`, `Tt` (definitionally the NWF ones). -/
theorem n_row3 (h r : ℝ) (j : Fin 24) :
    ZPN209.litN h r 3 j = (if j = 3 then 2 * r ^ 4 else 0) +
      (if j = 13 then 16 * r * h ^ 3 / 3 else 0) +
      (if j = 17 then 16 * r * h ^ 3 / 3 else 0) := by
  have hN : ZPN209.litN h r =
      r ^ 4 • ((Tx + Tt) + (Tx + Tt) * (Tx + Tt)) +
      (r ^ 2 * h ^ 2) • ((4 : ℝ) • Tx + (4 : ℝ) • ((Tx + Tt) * Tt + Tt * (Tx + Tt))) +
      (r * h ^ 3) • ((-(16 / 3 : ℝ)) • (Y * L) + (8 / 3 : ℝ) • (X * Tx) -
        (16 / 3 : ℝ) • (X * Tt) + (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))) +
      h ^ 4 • ((16 / 3 : ℝ) • Tt - (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)) :=
    CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r
  rw [hN]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    x_mul_row3, y_mul_row3, y_mul_row18, tx_mul_row3, tx_mul_row8, tx_mul_row9, tx_mul_row18,
    tx_mul_row22, tt_mul_row3, tt_mul_row8, tt_mul_row9, tt_mul_row18, tt_mul_row22,
    l_mul_row0, l_mul_row9, l_mul_row14, l_mul_row16,
    x_row3, y_row3, y_row18, tx_row3, tx_row8, tx_row9, tx_row18, tx_row22, tt_row3, tt_row8,
    tt_row9, tt_row18, tt_row22, l_row0, l_row9, l_row14, l_row16]
  split_ifs <;> ring


theorem slot3 : slot (3 : Fin 24) = 1 := Fin.ext (by simp only [slot]; decide)
theorem fibre3 : fibre (3 : Fin 24) = 0 := Fin.ext (by simp only [fibre]; decide)

theorem j_col1 (c : Fin 8) : KWCPhys363.j c 1 = 0 := by
  fin_cases c
  exacts [KWCPhysFrame007.j_entry0_1, KWCPhysFrame007.j_entry1_1,
    KWCPhysFrame007.j_entry2_1, KWCPhysFrame007.j_entry3_1,
    KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry5_1,
    KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry7_1]

theorem j_row1 (c : Fin 8) : KWCPhys363.j 1 c = 0 := by
  fin_cases c
  exacts [KWCPhysFrame007.j_entry1_0, KWCPhysFrame007.j_entry1_1,
    KWCPhysFrame007.j_entry1_2, KWCPhysFrame007.j_entry1_3,
    KWCPhysFrame007.j_entry1_4, KWCPhysFrame007.j_entry1_5,
    KWCPhysFrame007.j_entry1_6, KWCPhysFrame007.j_entry1_7]

theorem adT_row0 (f : Fin 3) : adT 0 f = 0 := by
  fin_cases f <;> simp [adT]

theorem adT_col0 (f : Fin 3) : adT f 0 = 0 := by
  fin_cases f <;> simp [adT]

theorem l_row3 (k : Fin 24) : L 3 k = 0 := by
  change (1 : Mat8) (slot 3) (slot k) * adT (fibre 3) (fibre k) = 0
  rw [fibre3, adT_row0, mul_zero]

theorem l_col3 (i : Fin 24) : L i 3 = 0 := by
  change (1 : Mat8) (slot i) (slot 3) * adT (fibre i) (fibre 3) = 0
  rw [fibre3, adT_col0, mul_zero]

theorem g_row3 (k : Fin 24) : G 3 k = 0 := by
  change KWCPhys363.j (slot 3) (slot k) * (1 : Mat3) (fibre 3) (fibre k) + L 3 k = 0
  rw [slot3, j_row1, l_row3]
  ring

theorem g_col3 (i : Fin 24) : G i 3 = 0 := by
  change KWCPhys363.j (slot i) (slot 3) * (1 : Mat3) (fibre i) (fibre 3) + L i 3 = 0
  rw [slot3, j_col1, l_col3]
  ring

noncomputable def mode (b : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  ((4 : ℂ) * Complex.I) • 1 + lift (G + b • L)

theorem mode_col3 (b : ℝ) (k : Fin 24) :
    mode b k 3 = if k = 3 then 4 * Complex.I else 0 := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Matrix.one_apply, g_col3, l_col3, mul_zero, add_zero]
  by_cases h3 : k = 3 <;> simp [h3]

theorem mode_row3 (b : ℝ) (k : Fin 24) :
    mode b 3 k = if k = 3 then 4 * Complex.I else 0 := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Matrix.one_apply, g_row3, l_row3, mul_zero, add_zero]
  by_cases h3 : k = 3 <;> simp [h3, eq_comm]

theorem gram_row3 (b : ℝ) (j : Fin 24) :
    ((mode b).conjTranspose * mode b) 3 j = if j = 3 then 16 else 0 := by
  have hs : ((mode b).conjTranspose * mode b) 3 j =
      star (4 * Complex.I) * mode b 3 j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_col3, sum24]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  rw [hs, mode_row3]
  by_cases h3 : j = 3 <;> simp [h3] <;>
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

/-! ## The literal residual and its row 3. -/

noncomputable def residual (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) •
    ((mode (a h)).conjTranspose * mode (a h) -
      (1 / 16 : ℂ) • ((mode 0).conjTranspose * mode 0)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) • 1

noncomputable def diagonal3 (h : ℝ) : ℝ :=
  15 * (p h)⁻¹ + 2 * (s h) ^ 4 * (h ^ 2 * (q h) ^ 2)⁻¹ +
    1 / (16 * h ^ 2) + 39 / 64

noncomputable def coupling3 (h : ℝ) : ℝ :=
  (h ^ 2 * (q h) ^ 2)⁻¹ * (16 * s h * h ^ 3 / 3)

theorem real_pow_re (x : ℝ) (n : ℕ) : ((x : ℂ)^n).re = x^n := by
  rw [← Complex.ofReal_pow]
  rfl

theorem real_pow_im (x : ℝ) (n : ℕ) : ((x : ℂ)^n).im = 0 := by
  rw [← Complex.ofReal_pow]
  rfl

theorem residual_row3 (h : ℝ) (j : Fin 24) :
    residual h 3 j = (if j = 3 then (diagonal3 h : ℂ) else 0) +
      (if j = 13 then (coupling3 h : ℂ) else 0) +
      (if j = 17 then (coupling3 h : ℂ) else 0) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row3, lift, Matrix.map_apply, n_row3, Matrix.one_apply]
  have h1 : (3 : Fin 24) ≠ 13 := by decide
  have h2 : (3 : Fin 24) ≠ 17 := by decide
  have h3' : (13 : Fin 24) ≠ 17 := by decide
  by_cases e3 : j = 3
  · subst e3
    simp only [h1, h2, ite_true, ite_false]
    apply Complex.ext <;>
    simp only [diagonal3, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    norm_num [real_pow_re, real_pow_im] <;> ring
  by_cases e13 : j = 13
  · subst e13
    simp only [Ne.symm h1, h3', ite_true, ite_false]
    apply Complex.ext <;>
    simp only [coupling3, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    norm_num [real_pow_re, real_pow_im, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
  by_cases e17 : j = 17
  · subst e17
    simp only [Ne.symm h2, Ne.symm h3', ite_true, ite_false]
    apply Complex.ext <;>
    simp only [coupling3, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    norm_num [real_pow_re, real_pow_im, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
  have e3' : (3 : Fin 24) ≠ j := Ne.symm e3
  simp only [e3, e13, e17, e3', ite_false]
  simp

noncomputable def realification (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun r c => Fin.addCases
    (fun a => Fin.addCases (fun b => (residual h a b).re)
      (fun b => -(residual h a b).im) c)
    (fun a => Fin.addCases (fun b => (residual h a b).im)
      (fun b => (residual h a b).re) c) r

theorem castLT3 (hh : (3 : Fin (24+24)).val < 24) :
    (Fin.castLT (3 : Fin (24+24)) hh : Fin 24) = 3 := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]

theorem subNat27 (hh : 24 ≤ (27 : Fin (24+24)).val) :
    Fin.subNat 24 (27 : Fin (24+24)) hh = (3 : Fin 24) := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]

theorem realification_row3 (h : ℝ) (j : Fin (24+24)) :
    realification h 3 j = if j = 3 then diagonal3 h
      else if j = 13 then coupling3 h else if j = 17 then coupling3 h else 0 := by
  fin_cases j <;> norm_num [realification, residual_row3,
    Fin.addCases, castLT3, subNat27, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row27 (h : ℝ) (j : Fin (24+24)) :
    realification h 27 j = if j = 27 then diagonal3 h
      else if j = 37 then coupling3 h else if j = 41 then coupling3 h else 0 := by
  fin_cases j <;> norm_num [realification, residual_row3,
    Fin.addCases, castLT3, subNat27, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

/-! ## The frozen certificate rows 3 and 27 (kernel-decided list identities). -/

noncomputable def alpha3 (z : ℝ) : ℝ :=
  960*z^2*(3+10*z^2+3*z^4)^2*(1+z^2)^2 +
  288*(1-z^2)^6*(1+z^2)^2 +
  (1-z^2)^2*(3+10*z^2+3*z^4)^2*(1+z^2)^2 +
  39*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2
noncomputable def beta3 (z : ℝ) : ℝ :=
  6144*z^3*(1-z^2)^3*(1+z^2)^2
noncomputable def scale (z : ℝ) : ℝ :=
  64*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2

theorem q_list3 : ∀ j : Fin (24+24),
    B557.pget B016.Q016 3 j.val =
      if j = 3 then [297, 0, 7899, 0, 77770, 0, 238485, 0, 334138, 0, 238485, 0, 77770, 0, 7899, 0, 297]
      else if j = 13 then [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0]
      else if j = 17 then [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0]
      else if j = 18 ∨ j = 24 ∨ j = 33 ∨ j = 38 ∨ j = 40 then
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      else [] := by
  decide +kernel

theorem q_list27 : ∀ j : Fin (24+24),
    B557.pget B016.Q016 27 j.val =
      if j = 27 then [297, 0, 7899, 0, 77770, 0, 238485, 0, 334138, 0, 238485, 0, 77770, 0, 7899, 0, 297]
      else if j = 37 then [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0]
      else if j = 41 then [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0]
      else if j = 0 ∨ j = 9 ∨ j = 14 ∨ j = 16 ∨ j = 42 then
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      else [] := by
  decide +kernel

theorem q_row3 (z : ℝ) (j : Fin (24+24)) :
    B557.pev (B557.pget B016.Q016 3 j.val) z =
      if j = 3 then alpha3 z else if j = 13 then beta3 z
        else if j = 17 then beta3 z else 0 := by
  rw [q_list3]
  split_ifs <;> simp [B557.pev, alpha3, beta3] <;> ring

theorem q_row27 (z : ℝ) (j : Fin (24+24)) :
    B557.pev (B557.pget B016.Q016 27 j.val) z =
      if j = 27 then alpha3 z else if j = 37 then beta3 z
        else if j = 41 then beta3 z else 0 := by
  rw [q_list27]
  split_ifs <;> simp [B557.pev, alpha3, beta3] <;> ring


/-! ## Strict half-angle chart `h = 2z/(1+z^2)` (ported, proved here). -/

theorem chart_p (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    p (2 * t / (1 + t ^ 2)) = (1 - t ^ 2) ^ 2 / (1 + t ^ 2) ^ 2 := by
  have hr : 0 < 1 + t ^ 2 := by positivity
  have hrn : 1 + t ^ 2 ≠ 0 := ne_of_gt hr
  unfold p
  field_simp
  <;> ring

theorem chart_s (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    s (2 * t / (1 + t ^ 2)) = (1 - t ^ 2) / (1 + t ^ 2) := by
  have hr : 0 < 1 + t ^ 2 := by positivity
  have hb : 0 < 1 - t ^ 2 := by nlinarith
  unfold s
  rw [chart_p t ht0 ht1]
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  field_simp

theorem chart_q (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    q (2 * t / (1 + t ^ 2)) =
      (3 * t ^ 4 + 10 * t ^ 2 + 3) / (3 * (1 + t ^ 2) ^ 2) := by
  have hr : 0 < 1 + t ^ 2 := by positivity
  have hrn : 1 + t ^ 2 ≠ 0 := ne_of_gt hr
  unfold q
  field_simp
  <;> ring

/-! ## Clearing denominators on the strict chart `0<z<1`. -/

theorem clear_diagonal3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * diagonal3 (2*z/(1+z^2)) = alpha3 z := by
  have hp := chart_p z hz0 hz1
  have hs := chart_s z hz0 hz1
  have hq := chart_q z hz0 hz1
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold diagonal3
  rw [hp, hs, hq]
  unfold scale alpha3
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear_coupling3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * coupling3 (2*z/(1+z^2)) = beta3 z := by
  have hs := chart_s z hz0 hz1
  have hq := chart_q z hz0 hz1
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold coupling3
  rw [hs, hq]
  unfold scale beta3
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem literal_rows_reduced
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24))
    (hi : i.val = 3 ∨ i.val = 27) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  rcases hi with hi | hi
  · have he : i = (3 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 3 j.val) z = _
    rw [q_row3, realification_row3]
    split_ifs <;> simp only [mul_zero,
      clear_diagonal3 z hz0 hz1, clear_coupling3 z hz0 hz1]
  · have he : i = (27 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 27 j.val) z = _
    rw [q_row27, realification_row27]
    split_ifs <;> simp only [mul_zero,
      clear_diagonal3 z hz0 hz1, clear_coupling3 z hz0 hz1]
end Row03

section Port03
open Row03
theorem literal_tail016_row_03
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 3 ∨ i.val = 27) :
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let F4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let J4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift G;
    let R4 : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) •
        (F4.conjTranspose * F4 -
          (1 / 16 : ℂ) • (J4.conjTranspose * J4)) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) •
        (1 : Matrix (Fin 24) (Fin 24) ℂ);
    let Ar : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases
          (fun b => (R4 a b).re) (fun b => -(R4 a b).im) c)
        (fun a => Fin.addCases
          (fun b => (R4 a b).im) (fun b => (R4 a b).re) c) r;
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      (64 * z ^ 2 * (1 - z ^ 2) ^ 2 *
        (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Ar i j := by
  intro h F4 J4 R4 Ar
  have hR : R4 = Row03.residual h := by
    simp only [R4, F4, J4, Row03.residual, Row03.mode, zero_smul, add_zero]
  have hA : Ar = Row03.realification h := by
    exact congrArg ((fun (R : Matrix (Fin 24) (Fin 24) ℂ) =>
      fun (r c : Fin (24+24)) => Fin.addCases
        (fun (a : Fin 24) => Fin.addCases
          (fun (b : Fin 24) => (R a b).re) (fun (b : Fin 24) => -(R a b).im) c)
        (fun (a : Fin 24) => Fin.addCases
          (fun (b : Fin 24) => (R a b).im) (fun (b : Fin 24) => (R a b).re) c) r) :
      Matrix (Fin 24) (Fin 24) ℂ → Matrix (Fin (24+24)) (Fin (24+24)) ℝ) hR
  rw [hA]
  exact Row03.literal_rows_reduced z hz0 hz1 i j hi
end Port03

end CPhysTail016Rows02_03Clearing240
