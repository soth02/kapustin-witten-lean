import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import K016Cert
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysTail016Rows11_12Clearing240

namespace Row11
open CPhysOutputHermitianSymmetries134 (lift)

/-! Rows 11 and 35 of the realified literal residual against B016.Q016.
Row 35 = natAdd 24 11 reads the same complex row R4 11. Sparse rows are proved from the
literal signed matrices; the meridian numerator row uses the accepted NWF normal form. -/

noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT

theorem mul_row {A B : Mat24} {i : Fin 24} {f : Fin 24 → ℝ}
    (hA : ∀ k, A i k = f k) (j : Fin 24) : (A * B) i j = ∑ k, f k * B k j := by
  rw [Matrix.mul_apply]
  simp only [hA]

theorem tx_r11 : ∀ j : Fin 24, Tx 11 j = (if j = 12 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r11 : ∀ j : Fin 24, Tt 11 j = (if j = 19 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r11 : ∀ j : Fin 24, (Tx + Tt) 11 j = (if j = 12 then (-1 : ℝ) else 0) + (if j = 19 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r11, tt_r11]

theorem tx_r12 : ∀ j : Fin 24, Tx 12 j = (if j = 11 then (-1 : ℝ) else 0) + (if j = 19 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r12 : ∀ j : Fin 24, Tt 12 j = 0 := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r12 : ∀ j : Fin 24, (Tx + Tt) 12 j = (if j = 11 then (-1 : ℝ) else 0) + (if j = 19 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r12, tt_r12]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r19 : ∀ j : Fin 24, Tx 19 j = (if j = 12 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r19 : ∀ j : Fin 24, Tt 19 j = (if j = 11 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r19 : ∀ j : Fin 24, (Tx + Tt) 19 j = (if j = 11 then (1 : ℝ) else 0) + (if j = 12 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r19, tt_r19]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_t_t_r11 : ∀ j : Fin 24, ((Tx + Tt) * (Tx + Tt)) 11 j = (if j = 11 then (2 : ℝ) else 0) + (if j = 12 then (-1 : ℝ) else 0) + (if j = 19 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r11]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r12, t_r19]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_t_tt_r11 : ∀ j : Fin 24, ((Tx + Tt) * Tt) 11 j = (if j = 11 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r11]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r12, tt_r19]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tt_t_r11 : ∀ j : Fin 24, (Tt * (Tx + Tt)) 11 j = (if j = 11 then (1 : ℝ) else 0) + (if j = 12 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r11]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r19]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_r11 : ∀ j : Fin 24, Y 11 j = (if j = 5 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r5 : ∀ j : Fin 24, L 5 j = (if j = 4 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_l_r11 : ∀ j : Fin 24, (Y * L) 11 j = (if j = 4 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r11]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r5]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_r11 : ∀ j : Fin 24, X 11 j = (if j = 2 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r2 : ∀ j : Fin 24, Tx 2 j = (if j = 21 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tx_r11 : ∀ j : Fin 24, (X * Tx) 11 j = (if j = 21 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r11]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r2 : ∀ j : Fin 24, Tt 2 j = (if j = 4 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tt_r11 : ∀ j : Fin 24, (X * Tt) 11 j = (if j = 4 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r11]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r4 : ∀ j : Fin 24, Tx 4 j = (if j = 21 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_l_tx_r5 : ∀ j : Fin 24, (L * Tx) 5 j = (if j = 21 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row l_r5]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r4]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r5 : ∀ j : Fin 24, Tx 5 j = (if j = 6 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r6 : ∀ j : Fin 24, L 6 j = 0 := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tx_l_r5 : ∀ j : Fin 24, (Tx * L) 5 j = 0 := by
  intro j
  rw [mul_row tx_r5]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r6]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem sub_mul_l_tx_mul_tx_l_r5 : ∀ j : Fin 24, (L * Tx - Tx * L) 5 j = (if j = 21 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.sub_apply, mul_l_tx_r5, mul_tx_l_r5]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_sub_mul_l_tx_mul_tx_l_r11 : ∀ j : Fin 24, (Y * (L * Tx - Tx * L)) 11 j = (if j = 21 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r11]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, sub_mul_l_tx_mul_tx_l_r5]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_r2 : ∀ j : Fin 24, Y 2 j = (if j = 20 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_y_r11 : ∀ j : Fin 24, (X * Y) 11 j = (if j = 20 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r11]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, y_r2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r20 : ∀ j : Fin 24, L 20 j = (if j = 19 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_mul_x_y_l_r11 : ∀ j : Fin 24, (X * Y * L) 11 j = (if j = 19 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row mul_x_y_r11]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tt_tt_r11 : ∀ j : Fin 24, (Tt * Tt) 11 j = (if j = 11 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r11]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r19]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r11 : ∀ j : Fin 24, L 11 j = (if j = 10 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r10 : ∀ j : Fin 24, L 10 j = (if j = 11 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]


theorem nwf (h r : ℝ) : ZPN209.litN h r =
    r ^ 4 • ((Tx + Tt) + (Tx + Tt) * (Tx + Tt)) +
    (r ^ 2 * h ^ 2) • ((4 : ℝ) • Tx + (4 : ℝ) • ((Tx + Tt) * Tt + Tt * (Tx + Tt))) +
    (r * h ^ 3) • ((-(16 / 3 : ℝ)) • (Y * L) + (8 / 3 : ℝ) • (X * Tx) -
      (16 / 3 : ℝ) • (X * Tt) + (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))) +
    h ^ 4 • ((16 / 3 : ℝ) • Tt - (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)) :=
  CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r

theorem n_r11 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 11 j =
    (if j = 4 then -32*h ^ 3*r/3 else 0) +
    (if j = 11 then 16*h ^ 4 + 8*h ^ 2*r ^ 2 + 2*r ^ 4 else 0) +
    (if j = 12 then -8*h ^ 2*r ^ 2 - 2*r ^ 4 else 0) +
    (if j = 19 then 32*h ^ 4/3 + 2*r ^ 4 else 0) := by
  rw [nwf]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    tx_r11, tt_r11, t_r11, tx_r12, tt_r12, t_r12, tx_r19, tt_r19, t_r19, mul_t_t_r11, mul_t_tt_r11, mul_tt_t_r11, y_r11, l_r5, mul_y_l_r11, x_r11, tx_r2, mul_x_tx_r11, tt_r2, mul_x_tt_r11, tx_r4, mul_l_tx_r5, tx_r5, l_r6, mul_tx_l_r5, sub_mul_l_tx_mul_tx_l_r5, mul_y_sub_mul_l_tx_mul_tx_l_r11, y_r2, mul_x_y_r11, l_r20, mul_mul_x_y_l_r11, mul_tt_tt_r11, l_r11, l_r10]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

/-! ## Gram side for row 11 (slot 3, fibre 2; j-row partner slot 6 with j 3 6 = -1). Lemmas for rows 10, 11, 20
are verbatim from the accepted S16RB19_20 gram19/gram20 templates; the column-11 and Gram-row-11 lemmas are new. -/

theorem j_row6 (c : Fin 8) : KWCPhys363.j 6 c = if c.val = 3 then 1 else 0 := by
  fin_cases c
  · exact KWCPhysFrame007.j_entry6_0.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry6_1.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry6_2.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry6_3.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry6_4.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry6_5.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry6_6.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry6_7.trans (by norm_num)

theorem j_row3 (c : Fin 8) : KWCPhys363.j 3 c = if c.val = 6 then -1 else 0 := by
  fin_cases c
  · exact KWCPhysFrame007.j_entry3_0.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry3_1.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry3_2.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry3_3.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry3_4.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry3_5.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry3_6.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry3_7.trans (by norm_num)

theorem slot20 : slot (20 : Fin 24) = 6 := Fin.ext (by simp only [slot]; decide)
theorem slot11 : slot (11 : Fin 24) = 3 := Fin.ext (by simp only [slot]; decide)
theorem slot10 : slot (10 : Fin 24) = 3 := Fin.ext (by simp only [slot]; decide)
theorem fibre10 : fibre (10 : Fin 24) = 1 := Fin.ext (by simp only [fibre]; decide)

theorem g_r20 (k : Fin 24) : G 20 k = (if k = 19 then (1 : ℝ) else 0) + (if k = 11 then (1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 20) (slot k) * (1 : Mat3) (fibre 20) (fibre k) + L 20 k = _
  rw [slot20, j_row6, l_r20]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem g_r11 (k : Fin 24) : G 11 k = (if k = 20 then (-1 : ℝ) else 0) + (if k = 10 then (1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 11) (slot k) * (1 : Mat3) (fibre 11) (fibre k) + L 11 k = _
  rw [slot11, j_row3, l_r11]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem g_r10 (k : Fin 24) : G 10 k = (if k = 19 then (-1 : ℝ) else 0) + (if k = 11 then (-1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 10) (slot k) * (1 : Mat3) (fibre 10) (fibre k) + L 10 k = _
  rw [slot10, fibre10, j_row3, l_r10 k]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem g_c11 (k : Fin 24) : G k 11 = -G 11 k := by
  have hs := congrArg (fun A : Mat24 => A 11 k) KWCPhysFrame007.G_skew
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hs
  exact hs

theorem l_c11 : ∀ j : Fin 24, L j 11 = (if j = 10 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

noncomputable def mode (b : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  ((4 : ℂ) * Complex.I) • 1 + lift (G + b • L)

theorem mode_r20 (b : ℝ) (j : Fin 24) : mode b 20 j =
    (if j = 20 then 4 * Complex.I else 0) + (if j = 19 then ((1 + b : ℝ) : ℂ) else 0) +
      (if j = 11 then ((1 : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r20, l_r20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_r11 (b : ℝ) (j : Fin 24) : mode b 11 j =
    (if j = 11 then 4 * Complex.I else 0) + (if j = 20 then ((-1 : ℝ) : ℂ) else 0) +
      (if j = 10 then ((1 + b : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r11, l_r11]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_r10 (b : ℝ) (j : Fin 24) : mode b 10 j =
    (if j = 19 then ((-1 : ℝ) : ℂ) else 0) + (if j = 10 then 4 * Complex.I else 0) +
      (if j = 11 then ((-(1 + b) : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r10, l_r10]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_c11 (b : ℝ) (k : Fin 24) : mode b k 11 =
    (if k = 11 then 4 * Complex.I else 0) + (if k = 10 then ((-(1 + b) : ℝ) : ℂ) else 0) +
      (if k = 20 then ((1 : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_c11, g_r11, l_r11, l_c11]
  fin_cases k <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_r11 (b : ℝ) (j : Fin 24) :
    ((mode b).conjTranspose * mode b) 11 j =
      (if j = 11 then ((17 + (1 + b) ^ 2 : ℝ) : ℂ) else 0) +
      (if j = 10 then ((-(8 * (1 + b)) : ℝ) : ℂ) * Complex.I else 0) +
      (if j = 19 then ((2 * (1 + b) : ℝ) : ℂ) else 0) +
      (if j = 20 then ((8 : ℝ) : ℂ) * Complex.I else 0) := by
  have hs : ((mode b).conjTranspose * mode b) 11 j =
      star (4 * Complex.I) * mode b 11 j + star (((-(1 + b) : ℝ) : ℂ)) * mode b 10 j +
        star (((1 : ℝ) : ℂ)) * mode b 20 j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_c11, star_add,
      apply_ite (star : ℂ → ℂ), star_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hs, mode_r11, mode_r10, mode_r20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, sq] <;> ring

/-! ## The literal residual and its row 11. -/

noncomputable def residual (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) •
    ((mode (a h)).conjTranspose * mode (a h) -
      (1 / 16 : ℂ) • ((mode 0).conjTranspose * mode 0)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) • 1

noncomputable def c4 (h : ℝ) : ℝ :=
  (h ^ 2 * (q h) ^ 2)⁻¹ * (-32*h ^ 3*s h/3)
noncomputable def ei10 (h : ℝ) : ℝ := (p h)⁻¹ * (-(8 * (1 + a h)) + 1 / 2)
noncomputable def c11 (h : ℝ) : ℝ :=
  (p h)⁻¹ * (17 + (1 + a h) ^ 2 - 18 / 16) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * (16*h ^ 4 + 8*h ^ 2*s h ^ 2 + 2*s h ^ 4) +
  (1 / (16 * h ^ 2) + 39 / 64)
noncomputable def c12 (h : ℝ) : ℝ :=
  (h ^ 2 * (q h) ^ 2)⁻¹ * (-8*h ^ 2*s h ^ 2 - 2*s h ^ 4)
noncomputable def c19 (h : ℝ) : ℝ :=
  (p h)⁻¹ * (2 * (1 + a h) - 2 / 16) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * (32*h ^ 4/3 + 2*s h ^ 4)
noncomputable def ei20 (h : ℝ) : ℝ := (p h)⁻¹ * (8 - 1 / 2)

theorem residual_r11 (h : ℝ) (j : Fin 24) : residual h 11 j =
    (if j = 4 then (c4 h : ℂ) else 0) + (if j = 10 then (ei10 h : ℂ) * Complex.I else 0) + (if j = 11 then (c11 h : ℂ) else 0) + (if j = 12 then (c12 h : ℂ) else 0) + (if j = 19 then (c19 h : ℂ) else 0) + (if j = 20 then (ei20 h : ℂ) * Complex.I else 0) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_r11, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r11, Matrix.one_apply]
  by_cases e4 : j = 4
  · subst e4
    simp only [if_true, if_neg (show ¬ (((4 : Fin 24)) = 10) by decide), if_neg (show ¬ (((4 : Fin 24)) = 11) by decide), if_neg (show ¬ (((4 : Fin 24)) = 12) by decide), if_neg (show ¬ (((4 : Fin 24)) = 19) by decide), if_neg (show ¬ (((4 : Fin 24)) = 20) by decide), if_neg (show ¬ (((10 : Fin 24)) = 4) by decide), if_neg (show ¬ (((10 : Fin 24)) = 11) by decide), if_neg (show ¬ (((10 : Fin 24)) = 12) by decide), if_neg (show ¬ (((10 : Fin 24)) = 19) by decide), if_neg (show ¬ (((10 : Fin 24)) = 20) by decide), if_neg (show ¬ (((11 : Fin 24)) = 4) by decide), if_neg (show ¬ (((11 : Fin 24)) = 10) by decide), if_neg (show ¬ (((11 : Fin 24)) = 12) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 20) by decide), if_neg (show ¬ (((12 : Fin 24)) = 4) by decide), if_neg (show ¬ (((12 : Fin 24)) = 10) by decide), if_neg (show ¬ (((12 : Fin 24)) = 11) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 20) by decide), if_neg (show ¬ (((19 : Fin 24)) = 4) by decide), if_neg (show ¬ (((19 : Fin 24)) = 10) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide), if_neg (show ¬ (((19 : Fin 24)) = 20) by decide), if_neg (show ¬ (((20 : Fin 24)) = 4) by decide), if_neg (show ¬ (((20 : Fin 24)) = 10) by decide), if_neg (show ¬ (((20 : Fin 24)) = 11) by decide), if_neg (show ¬ (((20 : Fin 24)) = 12) by decide), if_neg (show ¬ (((20 : Fin 24)) = 19) by decide)]
    simp only [c4]; push_cast; ring
  by_cases e10 : j = 10
  · subst e10
    simp only [if_true, if_neg (show ¬ (((4 : Fin 24)) = 10) by decide), if_neg (show ¬ (((4 : Fin 24)) = 11) by decide), if_neg (show ¬ (((4 : Fin 24)) = 12) by decide), if_neg (show ¬ (((4 : Fin 24)) = 19) by decide), if_neg (show ¬ (((4 : Fin 24)) = 20) by decide), if_neg (show ¬ (((10 : Fin 24)) = 4) by decide), if_neg (show ¬ (((10 : Fin 24)) = 11) by decide), if_neg (show ¬ (((10 : Fin 24)) = 12) by decide), if_neg (show ¬ (((10 : Fin 24)) = 19) by decide), if_neg (show ¬ (((10 : Fin 24)) = 20) by decide), if_neg (show ¬ (((11 : Fin 24)) = 4) by decide), if_neg (show ¬ (((11 : Fin 24)) = 10) by decide), if_neg (show ¬ (((11 : Fin 24)) = 12) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 20) by decide), if_neg (show ¬ (((12 : Fin 24)) = 4) by decide), if_neg (show ¬ (((12 : Fin 24)) = 10) by decide), if_neg (show ¬ (((12 : Fin 24)) = 11) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 20) by decide), if_neg (show ¬ (((19 : Fin 24)) = 4) by decide), if_neg (show ¬ (((19 : Fin 24)) = 10) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide), if_neg (show ¬ (((19 : Fin 24)) = 20) by decide), if_neg (show ¬ (((20 : Fin 24)) = 4) by decide), if_neg (show ¬ (((20 : Fin 24)) = 10) by decide), if_neg (show ¬ (((20 : Fin 24)) = 11) by decide), if_neg (show ¬ (((20 : Fin 24)) = 12) by decide), if_neg (show ¬ (((20 : Fin 24)) = 19) by decide)]
    simp only [ei10]; push_cast; ring
  by_cases e11 : j = 11
  · subst e11
    simp only [if_true, if_neg (show ¬ (((4 : Fin 24)) = 10) by decide), if_neg (show ¬ (((4 : Fin 24)) = 11) by decide), if_neg (show ¬ (((4 : Fin 24)) = 12) by decide), if_neg (show ¬ (((4 : Fin 24)) = 19) by decide), if_neg (show ¬ (((4 : Fin 24)) = 20) by decide), if_neg (show ¬ (((10 : Fin 24)) = 4) by decide), if_neg (show ¬ (((10 : Fin 24)) = 11) by decide), if_neg (show ¬ (((10 : Fin 24)) = 12) by decide), if_neg (show ¬ (((10 : Fin 24)) = 19) by decide), if_neg (show ¬ (((10 : Fin 24)) = 20) by decide), if_neg (show ¬ (((11 : Fin 24)) = 4) by decide), if_neg (show ¬ (((11 : Fin 24)) = 10) by decide), if_neg (show ¬ (((11 : Fin 24)) = 12) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 20) by decide), if_neg (show ¬ (((12 : Fin 24)) = 4) by decide), if_neg (show ¬ (((12 : Fin 24)) = 10) by decide), if_neg (show ¬ (((12 : Fin 24)) = 11) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 20) by decide), if_neg (show ¬ (((19 : Fin 24)) = 4) by decide), if_neg (show ¬ (((19 : Fin 24)) = 10) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide), if_neg (show ¬ (((19 : Fin 24)) = 20) by decide), if_neg (show ¬ (((20 : Fin 24)) = 4) by decide), if_neg (show ¬ (((20 : Fin 24)) = 10) by decide), if_neg (show ¬ (((20 : Fin 24)) = 11) by decide), if_neg (show ¬ (((20 : Fin 24)) = 12) by decide), if_neg (show ¬ (((20 : Fin 24)) = 19) by decide)]
    simp only [c11]; push_cast; ring
  by_cases e12 : j = 12
  · subst e12
    simp only [if_true, if_neg (show ¬ (((4 : Fin 24)) = 10) by decide), if_neg (show ¬ (((4 : Fin 24)) = 11) by decide), if_neg (show ¬ (((4 : Fin 24)) = 12) by decide), if_neg (show ¬ (((4 : Fin 24)) = 19) by decide), if_neg (show ¬ (((4 : Fin 24)) = 20) by decide), if_neg (show ¬ (((10 : Fin 24)) = 4) by decide), if_neg (show ¬ (((10 : Fin 24)) = 11) by decide), if_neg (show ¬ (((10 : Fin 24)) = 12) by decide), if_neg (show ¬ (((10 : Fin 24)) = 19) by decide), if_neg (show ¬ (((10 : Fin 24)) = 20) by decide), if_neg (show ¬ (((11 : Fin 24)) = 4) by decide), if_neg (show ¬ (((11 : Fin 24)) = 10) by decide), if_neg (show ¬ (((11 : Fin 24)) = 12) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 20) by decide), if_neg (show ¬ (((12 : Fin 24)) = 4) by decide), if_neg (show ¬ (((12 : Fin 24)) = 10) by decide), if_neg (show ¬ (((12 : Fin 24)) = 11) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 20) by decide), if_neg (show ¬ (((19 : Fin 24)) = 4) by decide), if_neg (show ¬ (((19 : Fin 24)) = 10) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide), if_neg (show ¬ (((19 : Fin 24)) = 20) by decide), if_neg (show ¬ (((20 : Fin 24)) = 4) by decide), if_neg (show ¬ (((20 : Fin 24)) = 10) by decide), if_neg (show ¬ (((20 : Fin 24)) = 11) by decide), if_neg (show ¬ (((20 : Fin 24)) = 12) by decide), if_neg (show ¬ (((20 : Fin 24)) = 19) by decide)]
    simp only [c12]; push_cast; ring
  by_cases e19 : j = 19
  · subst e19
    simp only [if_true, if_neg (show ¬ (((4 : Fin 24)) = 10) by decide), if_neg (show ¬ (((4 : Fin 24)) = 11) by decide), if_neg (show ¬ (((4 : Fin 24)) = 12) by decide), if_neg (show ¬ (((4 : Fin 24)) = 19) by decide), if_neg (show ¬ (((4 : Fin 24)) = 20) by decide), if_neg (show ¬ (((10 : Fin 24)) = 4) by decide), if_neg (show ¬ (((10 : Fin 24)) = 11) by decide), if_neg (show ¬ (((10 : Fin 24)) = 12) by decide), if_neg (show ¬ (((10 : Fin 24)) = 19) by decide), if_neg (show ¬ (((10 : Fin 24)) = 20) by decide), if_neg (show ¬ (((11 : Fin 24)) = 4) by decide), if_neg (show ¬ (((11 : Fin 24)) = 10) by decide), if_neg (show ¬ (((11 : Fin 24)) = 12) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 20) by decide), if_neg (show ¬ (((12 : Fin 24)) = 4) by decide), if_neg (show ¬ (((12 : Fin 24)) = 10) by decide), if_neg (show ¬ (((12 : Fin 24)) = 11) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 20) by decide), if_neg (show ¬ (((19 : Fin 24)) = 4) by decide), if_neg (show ¬ (((19 : Fin 24)) = 10) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide), if_neg (show ¬ (((19 : Fin 24)) = 20) by decide), if_neg (show ¬ (((20 : Fin 24)) = 4) by decide), if_neg (show ¬ (((20 : Fin 24)) = 10) by decide), if_neg (show ¬ (((20 : Fin 24)) = 11) by decide), if_neg (show ¬ (((20 : Fin 24)) = 12) by decide), if_neg (show ¬ (((20 : Fin 24)) = 19) by decide)]
    simp only [c19]; push_cast; ring
  by_cases e20 : j = 20
  · subst e20
    simp only [if_true, if_neg (show ¬ (((4 : Fin 24)) = 10) by decide), if_neg (show ¬ (((4 : Fin 24)) = 11) by decide), if_neg (show ¬ (((4 : Fin 24)) = 12) by decide), if_neg (show ¬ (((4 : Fin 24)) = 19) by decide), if_neg (show ¬ (((4 : Fin 24)) = 20) by decide), if_neg (show ¬ (((10 : Fin 24)) = 4) by decide), if_neg (show ¬ (((10 : Fin 24)) = 11) by decide), if_neg (show ¬ (((10 : Fin 24)) = 12) by decide), if_neg (show ¬ (((10 : Fin 24)) = 19) by decide), if_neg (show ¬ (((10 : Fin 24)) = 20) by decide), if_neg (show ¬ (((11 : Fin 24)) = 4) by decide), if_neg (show ¬ (((11 : Fin 24)) = 10) by decide), if_neg (show ¬ (((11 : Fin 24)) = 12) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 20) by decide), if_neg (show ¬ (((12 : Fin 24)) = 4) by decide), if_neg (show ¬ (((12 : Fin 24)) = 10) by decide), if_neg (show ¬ (((12 : Fin 24)) = 11) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 20) by decide), if_neg (show ¬ (((19 : Fin 24)) = 4) by decide), if_neg (show ¬ (((19 : Fin 24)) = 10) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide), if_neg (show ¬ (((19 : Fin 24)) = 20) by decide), if_neg (show ¬ (((20 : Fin 24)) = 4) by decide), if_neg (show ¬ (((20 : Fin 24)) = 10) by decide), if_neg (show ¬ (((20 : Fin 24)) = 11) by decide), if_neg (show ¬ (((20 : Fin 24)) = 12) by decide), if_neg (show ¬ (((20 : Fin 24)) = 19) by decide)]
    simp only [ei20]; push_cast; ring
  simp only [e4, e10, e11, e12, e19, e20, Ne.symm e11, if_false]
  push_cast; ring

noncomputable def realification (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun r c => Fin.addCases
    (fun a => Fin.addCases (fun b => (residual h a b).re)
      (fun b => -(residual h a b).im) c)
    (fun a => Fin.addCases (fun b => (residual h a b).im)
      (fun b => (residual h a b).re) c) r

theorem real_r11 (h : ℝ) (j : Fin (24+24)) : realification h 11 j =
    if j = 2 then 0 else if j = 4 then c4 h else if j = 11 then c11 h else if j = 12 then c12 h else if j = 19 then c19 h else if j = 25 then 0 else if j = 29 then 0 else if j = 34 then -ei10 h else if j = 39 then 0 else if j = 44 then -ei20 h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 11 b).re)
    (fun b : Fin 24 => -(residual h 11 b).im) j = _
  fin_cases j <;> norm_num [realification, residual_r11, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

theorem real_r35 (h : ℝ) (j : Fin (24+24)) : realification h 35 j =
    if j = 1 then 0 else if j = 5 then 0 else if j = 10 then ei10 h else if j = 15 then 0 else if j = 20 then ei20 h else if j = 26 then 0 else if j = 28 then c4 h else if j = 35 then c11 h else if j = 36 then c12 h else if j = 43 then c19 h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 11 b).im)
    (fun b : Fin 24 => (residual h 11 b).re) j = _
  fin_cases j <;> norm_num [realification, residual_r11, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

/-! ## The frozen certificate rows 11 and 35 (kernel-decided list identities, all 48 columns). -/

noncomputable def q11_4 (z : ℝ) : ℝ := (-12288)*z^3 + (12288)*z^5 + (24576)*z^7 + (-24576)*z^9 + (-12288)*z^11 + (12288)*z^13
noncomputable def q11_11 (z : ℝ) : ℝ := (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16
noncomputable def q11_12 (z : ℝ) : ℝ := (-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16
noncomputable def q11_19 (z : ℝ) : ℝ := (288)*z^0 + (-2376)*z^2 + (27408)*z^4 + (33096)*z^6 + (6048)*z^8 + (33096)*z^10 + (27408)*z^12 + (-2376)*z^14 + (288)*z^16
noncomputable def q11_34 (z : ℝ) : ℝ := (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14
noncomputable def q11_44 (z : ℝ) : ℝ := (-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14
noncomputable def q35_10 (z : ℝ) : ℝ := (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14
noncomputable def q35_20 (z : ℝ) : ℝ := (4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14
noncomputable def q35_28 (z : ℝ) : ℝ := (-12288)*z^3 + (12288)*z^5 + (24576)*z^7 + (-24576)*z^9 + (-12288)*z^11 + (12288)*z^13
noncomputable def q35_35 (z : ℝ) : ℝ := (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16
noncomputable def q35_36 (z : ℝ) : ℝ := (-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16
noncomputable def q35_43 (z : ℝ) : ℝ := (288)*z^0 + (-2376)*z^2 + (27408)*z^4 + (33096)*z^6 + (6048)*z^8 + (33096)*z^10 + (27408)*z^12 + (-2376)*z^14 + (288)*z^16

theorem q_list11 : ∀ j : Fin (24+24), B557.pget B016.Q016 11 j.val =
    if j = 2 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 4 then [0, 0, 0, -12288, 0, 12288, 0, 24576, 0, -24576, 0, -12288, 0, 12288, 0, 0, 0] else if j = 11 then [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] else if j = 12 then [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] else if j = 19 then [288, 0, -2376, 0, 27408, 0, 33096, 0, 6048, 0, 33096, 0, 27408, 0, -2376, 0, 288] else if j = 25 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 29 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 34 then [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] else if j = 39 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 44 then [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] else [] := by
  decide +kernel

theorem q_list35 : ∀ j : Fin (24+24), B557.pget B016.Q016 35 j.val =
    if j = 1 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 5 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 10 then [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] else if j = 15 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 20 then [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] else if j = 26 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 28 then [0, 0, 0, -12288, 0, 12288, 0, 24576, 0, -24576, 0, -12288, 0, 12288, 0, 0, 0] else if j = 35 then [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] else if j = 36 then [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] else if j = 43 then [288, 0, -2376, 0, 27408, 0, 33096, 0, 6048, 0, 33096, 0, 27408, 0, -2376, 0, 288] else [] := by
  decide +kernel

theorem pev_l0 (z : ℝ) : B557.pev [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] z = (-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l1 (z : ℝ) : B557.pev [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] z = (-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l2 (z : ℝ) : B557.pev [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] z = (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l3 (z : ℝ) : B557.pev [0, 0, 0, -12288, 0, 12288, 0, 24576, 0, -24576, 0, -12288, 0, 12288, 0, 0, 0] z = (-12288)*z^3 + (12288)*z^5 + (24576)*z^7 + (-24576)*z^9 + (-12288)*z^11 + (12288)*z^13 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l4 (z : ℝ) : B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l5 (z : ℝ) : B557.pev [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] z = (4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l6 (z : ℝ) : B557.pev [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] z = (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l7 (z : ℝ) : B557.pev [288, 0, -2376, 0, 27408, 0, 33096, 0, 6048, 0, 33096, 0, 27408, 0, -2376, 0, 288] z = (288)*z^0 + (-2376)*z^2 + (27408)*z^4 + (33096)*z^6 + (6048)*z^8 + (33096)*z^10 + (27408)*z^12 + (-2376)*z^14 + (288)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l8 (z : ℝ) : B557.pev [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] z = (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem q_row11 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 11 j.val) z =
    if j = 2 then (0) else if j = 4 then ((-12288)*z^3 + (12288)*z^5 + (24576)*z^7 + (-24576)*z^9 + (-12288)*z^11 + (12288)*z^13) else if j = 11 then ((297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16) else if j = 12 then ((-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16) else if j = 19 then ((288)*z^0 + (-2376)*z^2 + (27408)*z^4 + (33096)*z^6 + (6048)*z^8 + (33096)*z^10 + (27408)*z^12 + (-2376)*z^14 + (288)*z^16) else if j = 25 then (0) else if j = 29 then (0) else if j = 34 then ((-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14) else if j = 39 then (0) else if j = 44 then ((-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14) else 0 := by
  rw [q_list11]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, pev_l5, pev_l6, pev_l7, pev_l8, B557.pev_nil]

theorem q_row35 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 35 j.val) z =
    if j = 1 then (0) else if j = 5 then (0) else if j = 10 then ((4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14) else if j = 15 then (0) else if j = 20 then ((4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14) else if j = 26 then (0) else if j = 28 then ((-12288)*z^3 + (12288)*z^5 + (24576)*z^7 + (-24576)*z^9 + (-12288)*z^11 + (12288)*z^13) else if j = 35 then ((297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16) else if j = 36 then ((-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16) else if j = 43 then ((288)*z^0 + (-2376)*z^2 + (27408)*z^4 + (33096)*z^6 + (6048)*z^8 + (33096)*z^10 + (27408)*z^12 + (-2376)*z^14 + (288)*z^16) else 0 := by
  rw [q_list35]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, pev_l5, pev_l6, pev_l7, pev_l8, B557.pev_nil]

noncomputable def scale (z : ℝ) : ℝ := 64 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2

/-- Strict half-angle chart, proved here from the literal p, s, q. -/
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
    scale z * (c4 h) = q11_4 z ∧ scale z * (c11 h) = q11_11 z ∧ scale z * (c12 h) = q11_12 z ∧ scale z * (c19 h) = q11_19 z ∧ scale z * (-ei10 h) = q11_34 z ∧ scale z * (-ei20 h) = q11_44 z ∧ scale z * (ei10 h) = q35_10 z ∧ scale z * (ei20 h) = q35_20 z := by
  intro h
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  have ha : a h = -2 * ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 /
      ((3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2)) := by
    simp only [a, h, hp, hq]
  simp only [c4, c11, c12, c19, ei10, ei20, ha, hp, hs, hq, h, scale,
    q11_4, q11_11, q11_12, q11_19, q11_34, q11_44, q35_10, q35_20]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem rows_reduced (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin (24 + 24))
    (hi : i.val = 11 ∨ i.val = 35) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2 * z / (1 + z ^ 2)) i j := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := clear_all z hz0 hz1
  rcases hi with hi | hi
  · have he : i = (11 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 11 j.val) z = _
    rw [q_row11, real_r11]
    simp only [mul_ite, mul_zero, e0, e1, e2, e3, e4, e5, e6, e7, q11_4, q11_11, q11_12, q11_19, q11_34, q11_44, q35_10, q35_20, q35_28, q35_35, q35_36, q35_43]
  · have he : i = (35 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 35 j.val) z = _
    rw [q_row35, real_r35]
    simp only [mul_ite, mul_zero, e0, e1, e2, e3, e4, e5, e6, e7, q11_4, q11_11, q11_12, q11_19, q11_34, q11_44, q35_10, q35_20, q35_28, q35_35, q35_36, q35_43]

theorem literal_tail016_row_11
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 11 ∨ i.val = 35) :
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
  have hR : R4 = residual h := by
    simp only [R4, F4, J4, residual, mode, zero_smul, add_zero]
  have hA : Ar = realification h := by
    simp only [Ar, hR]
    rfl
  rw [hA]
  exact rows_reduced z hz0 hz1 i j hi

end Row11

namespace Row12
open CPhysOutputHermitianSymmetries134 (lift)

/-! Rows 12 and 36 of the realified literal residual against B016.Q016.
Row 36 = natAdd 24 12 reads the same complex row R4 12. Sparse rows are proved from the
literal signed matrices; the meridian numerator row uses the accepted NWF normal form. -/

noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT

theorem mul_row {A B : Mat24} {i : Fin 24} {f : Fin 24 → ℝ}
    (hA : ∀ k, A i k = f k) (j : Fin 24) : (A * B) i j = ∑ k, f k * B k j := by
  rw [Matrix.mul_apply]
  simp only [hA]

theorem tx_r12 : ∀ j : Fin 24, Tx 12 j = (if j = 11 then (-1 : ℝ) else 0) + (if j = 19 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r12 : ∀ j : Fin 24, Tt 12 j = 0 := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r12 : ∀ j : Fin 24, (Tx + Tt) 12 j = (if j = 11 then (-1 : ℝ) else 0) + (if j = 19 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r12, tt_r12]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r11 : ∀ j : Fin 24, Tx 11 j = (if j = 12 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r11 : ∀ j : Fin 24, Tt 11 j = (if j = 19 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r11 : ∀ j : Fin 24, (Tx + Tt) 11 j = (if j = 12 then (-1 : ℝ) else 0) + (if j = 19 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r11, tt_r11]

theorem tx_r19 : ∀ j : Fin 24, Tx 19 j = (if j = 12 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r19 : ∀ j : Fin 24, Tt 19 j = (if j = 11 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r19 : ∀ j : Fin 24, (Tx + Tt) 19 j = (if j = 11 then (1 : ℝ) else 0) + (if j = 12 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r19, tt_r19]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_t_t_r12 : ∀ j : Fin 24, ((Tx + Tt) * (Tx + Tt)) 12 j = (if j = 11 then (-1 : ℝ) else 0) + (if j = 12 then (2 : ℝ) else 0) + (if j = 19 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r12]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r11, t_r19]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_t_tt_r12 : ∀ j : Fin 24, ((Tx + Tt) * Tt) 12 j = (if j = 11 then (-1 : ℝ) else 0) + (if j = 19 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r12]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r11, tt_r19]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tt_t_r12 : ∀ j : Fin 24, (Tt * (Tx + Tt)) 12 j = 0 := by
  intro j
  rw [mul_row tt_r12]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]

theorem y_r12 : ∀ j : Fin 24, Y 12 j = (if j = 6 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r6 : ∀ j : Fin 24, L 6 j = 0 := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_l_r12 : ∀ j : Fin 24, (Y * L) 12 j = 0 := by
  intro j
  rw [mul_row y_r12]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r6]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_r12 : ∀ j : Fin 24, X 12 j = (if j = 21 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r21 : ∀ j : Fin 24, Tx 21 j = (if j = 2 then (-1 : ℝ) else 0) + (if j = 4 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tx_r12 : ∀ j : Fin 24, (X * Tx) 12 j = (if j = 2 then (1 : ℝ) else 0) + (if j = 4 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r12]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r21]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r21 : ∀ j : Fin 24, Tt 21 j = 0 := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tt_r12 : ∀ j : Fin 24, (X * Tt) 12 j = 0 := by
  intro j
  rw [mul_row x_r12]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r21]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_l_tx_r6 : ∀ j : Fin 24, (L * Tx) 6 j = 0 := by
  intro j
  rw [mul_row l_r6]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]

theorem tx_r6 : ∀ j : Fin 24, Tx 6 j = (if j = 1 then (-1 : ℝ) else 0) + (if j = 5 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r1 : ∀ j : Fin 24, L 1 j = (if j = 2 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r5 : ∀ j : Fin 24, L 5 j = (if j = 4 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tx_l_r6 : ∀ j : Fin 24, (Tx * L) 6 j = (if j = 2 then (1 : ℝ) else 0) + (if j = 4 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row tx_r6]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r1, l_r5]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem sub_mul_l_tx_mul_tx_l_r6 : ∀ j : Fin 24, (L * Tx - Tx * L) 6 j = (if j = 2 then (-1 : ℝ) else 0) + (if j = 4 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.sub_apply, mul_l_tx_r6, mul_tx_l_r6]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_sub_mul_l_tx_mul_tx_l_r12 : ∀ j : Fin 24, (Y * (L * Tx - Tx * L)) 12 j = (if j = 2 then (1 : ℝ) else 0) + (if j = 4 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r12]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, sub_mul_l_tx_mul_tx_l_r6]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_r21 : ∀ j : Fin 24, Y 21 j = (if j = 15 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_y_r12 : ∀ j : Fin 24, (X * Y) 12 j = (if j = 15 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r12]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, y_r21]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r15 : ∀ j : Fin 24, L 15 j = 0 := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_mul_x_y_l_r12 : ∀ j : Fin 24, (X * Y * L) 12 j = 0 := by
  intro j
  rw [mul_row mul_x_y_r12]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r15]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tt_tt_r12 : ∀ j : Fin 24, (Tt * Tt) 12 j = 0 := by
  intro j
  rw [mul_row tt_r12]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]

theorem l_r12 : ∀ j : Fin 24, L 12 j = 0 := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]


theorem nwf (h r : ℝ) : ZPN209.litN h r =
    r ^ 4 • ((Tx + Tt) + (Tx + Tt) * (Tx + Tt)) +
    (r ^ 2 * h ^ 2) • ((4 : ℝ) • Tx + (4 : ℝ) • ((Tx + Tt) * Tt + Tt * (Tx + Tt))) +
    (r * h ^ 3) • ((-(16 / 3 : ℝ)) • (Y * L) + (8 / 3 : ℝ) • (X * Tx) -
      (16 / 3 : ℝ) • (X * Tt) + (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))) +
    h ^ 4 • ((16 / 3 : ℝ) • Tt - (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)) :=
  CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r

theorem n_r12 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 12 j =
    (if j = 2 then 16*h ^ 3*r/3 else 0) +
    (if j = 4 then -16*h ^ 3*r/3 else 0) +
    (if j = 11 then -8*h ^ 2*r ^ 2 - 2*r ^ 4 else 0) +
    (if j = 12 then 2*r ^ 4 else 0) +
    (if j = 19 then -8*h ^ 2*r ^ 2 - 2*r ^ 4 else 0) := by
  rw [nwf]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    tx_r12, tt_r12, t_r12, tx_r11, tt_r11, t_r11, tx_r19, tt_r19, t_r19, mul_t_t_r12, mul_t_tt_r12, mul_tt_t_r12, y_r12, l_r6, mul_y_l_r12, x_r12, tx_r21, mul_x_tx_r12, tt_r21, mul_x_tt_r12, mul_l_tx_r6, tx_r6, l_r1, l_r5, mul_tx_l_r6, sub_mul_l_tx_mul_tx_l_r6, mul_y_sub_mul_l_tx_mul_tx_l_r12, y_r21, mul_x_y_r12, l_r15, mul_mul_x_y_l_r12, mul_tt_tt_r12, l_r12]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

/-! ## Gram side for row 12 (slot 4, fibre 0): slot 4 has a zero `j`-row and `adT` a zero row 0,
so row and column 12 of `G` vanish and mode row 12 is `4i e12` (slot-4 `j4` lemma from accepted S16R13). -/

theorem j4 : ∀ m : Fin 8, KWCPhys363.j 4 m = 0 := by
  intro m
  fin_cases m
  exacts [KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2,
    KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5,
    KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7]

theorem slot12 : slot (12 : Fin 24) = 4 := Fin.ext rfl

theorem g_r12 (k : Fin 24) : G 12 k = 0 := by
  simp only [G, Matrix.add_apply, kr, slot12, j4, zero_mul, zero_add, l_r12]

theorem g_c12 (k : Fin 24) : G k 12 = 0 := by
  have hs := congrArg (fun A : Mat24 => A 12 k) KWCPhysFrame007.G_skew
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hs
  rw [hs, g_r12, neg_zero]

theorem l_c12 : ∀ j : Fin 24, L j 12 = 0 := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

noncomputable def mode (b : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  ((4 : ℂ) * Complex.I) • 1 + lift (G + b • L)

theorem mode_r12 (b : ℝ) (j : Fin 24) : mode b 12 j = if j = 12 then 4 * Complex.I else 0 := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r12, l_r12]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mode_c12 (b : ℝ) (k : Fin 24) : mode b k 12 = if k = 12 then 4 * Complex.I else 0 := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_c12, l_c12]
  fin_cases k <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem gram_r12 (b : ℝ) (j : Fin 24) :
    ((mode b).conjTranspose * mode b) 12 j = if j = 12 then ((16 : ℝ) : ℂ) else 0 := by
  have hs : ((mode b).conjTranspose * mode b) 12 j = star (4 * Complex.I) * mode b 12 j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_c12,
      apply_ite (star : ℂ → ℂ), star_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hs, mode_r12]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, sq] <;> ring

/-! ## The literal residual and its row 12. -/

noncomputable def residual (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) •
    ((mode (a h)).conjTranspose * mode (a h) -
      (1 / 16 : ℂ) • ((mode 0).conjTranspose * mode 0)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) • 1

noncomputable def c2 (h : ℝ) : ℝ :=
  (h ^ 2 * (q h) ^ 2)⁻¹ * (16*h ^ 3*s h/3)
noncomputable def c4 (h : ℝ) : ℝ :=
  (h ^ 2 * (q h) ^ 2)⁻¹ * (-16*h ^ 3*s h/3)
noncomputable def c11 (h : ℝ) : ℝ :=
  (h ^ 2 * (q h) ^ 2)⁻¹ * (-8*h ^ 2*s h ^ 2 - 2*s h ^ 4)
noncomputable def c12 (h : ℝ) : ℝ :=
  (p h)⁻¹ * (16 - 16 / 16) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * (2*s h ^ 4) +
  (1 / (16 * h ^ 2) + 39 / 64)
noncomputable def c19 (h : ℝ) : ℝ :=
  (h ^ 2 * (q h) ^ 2)⁻¹ * (-8*h ^ 2*s h ^ 2 - 2*s h ^ 4)

theorem residual_r12 (h : ℝ) (j : Fin 24) : residual h 12 j =
    (if j = 2 then (c2 h : ℂ) else 0) + (if j = 4 then (c4 h : ℂ) else 0) + (if j = 11 then (c11 h : ℂ) else 0) + (if j = 12 then (c12 h : ℂ) else 0) + (if j = 19 then (c19 h : ℂ) else 0) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_r12, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r12, Matrix.one_apply]
  by_cases e2 : j = 2
  · subst e2
    simp only [if_true, if_neg (show ¬ (((2 : Fin 24)) = 4) by decide), if_neg (show ¬ (((2 : Fin 24)) = 11) by decide), if_neg (show ¬ (((2 : Fin 24)) = 12) by decide), if_neg (show ¬ (((2 : Fin 24)) = 19) by decide), if_neg (show ¬ (((4 : Fin 24)) = 2) by decide), if_neg (show ¬ (((4 : Fin 24)) = 11) by decide), if_neg (show ¬ (((4 : Fin 24)) = 12) by decide), if_neg (show ¬ (((4 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 2) by decide), if_neg (show ¬ (((11 : Fin 24)) = 4) by decide), if_neg (show ¬ (((11 : Fin 24)) = 12) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 2) by decide), if_neg (show ¬ (((12 : Fin 24)) = 4) by decide), if_neg (show ¬ (((12 : Fin 24)) = 11) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((19 : Fin 24)) = 2) by decide), if_neg (show ¬ (((19 : Fin 24)) = 4) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide)]
    simp only [c2]; push_cast; ring
  by_cases e4 : j = 4
  · subst e4
    simp only [if_true, if_neg (show ¬ (((2 : Fin 24)) = 4) by decide), if_neg (show ¬ (((2 : Fin 24)) = 11) by decide), if_neg (show ¬ (((2 : Fin 24)) = 12) by decide), if_neg (show ¬ (((2 : Fin 24)) = 19) by decide), if_neg (show ¬ (((4 : Fin 24)) = 2) by decide), if_neg (show ¬ (((4 : Fin 24)) = 11) by decide), if_neg (show ¬ (((4 : Fin 24)) = 12) by decide), if_neg (show ¬ (((4 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 2) by decide), if_neg (show ¬ (((11 : Fin 24)) = 4) by decide), if_neg (show ¬ (((11 : Fin 24)) = 12) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 2) by decide), if_neg (show ¬ (((12 : Fin 24)) = 4) by decide), if_neg (show ¬ (((12 : Fin 24)) = 11) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((19 : Fin 24)) = 2) by decide), if_neg (show ¬ (((19 : Fin 24)) = 4) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide)]
    simp only [c4]; push_cast; ring
  by_cases e11 : j = 11
  · subst e11
    simp only [if_true, if_neg (show ¬ (((2 : Fin 24)) = 4) by decide), if_neg (show ¬ (((2 : Fin 24)) = 11) by decide), if_neg (show ¬ (((2 : Fin 24)) = 12) by decide), if_neg (show ¬ (((2 : Fin 24)) = 19) by decide), if_neg (show ¬ (((4 : Fin 24)) = 2) by decide), if_neg (show ¬ (((4 : Fin 24)) = 11) by decide), if_neg (show ¬ (((4 : Fin 24)) = 12) by decide), if_neg (show ¬ (((4 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 2) by decide), if_neg (show ¬ (((11 : Fin 24)) = 4) by decide), if_neg (show ¬ (((11 : Fin 24)) = 12) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 2) by decide), if_neg (show ¬ (((12 : Fin 24)) = 4) by decide), if_neg (show ¬ (((12 : Fin 24)) = 11) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((19 : Fin 24)) = 2) by decide), if_neg (show ¬ (((19 : Fin 24)) = 4) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide)]
    simp only [c11]; push_cast; ring
  by_cases e12 : j = 12
  · subst e12
    simp only [if_true, if_neg (show ¬ (((2 : Fin 24)) = 4) by decide), if_neg (show ¬ (((2 : Fin 24)) = 11) by decide), if_neg (show ¬ (((2 : Fin 24)) = 12) by decide), if_neg (show ¬ (((2 : Fin 24)) = 19) by decide), if_neg (show ¬ (((4 : Fin 24)) = 2) by decide), if_neg (show ¬ (((4 : Fin 24)) = 11) by decide), if_neg (show ¬ (((4 : Fin 24)) = 12) by decide), if_neg (show ¬ (((4 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 2) by decide), if_neg (show ¬ (((11 : Fin 24)) = 4) by decide), if_neg (show ¬ (((11 : Fin 24)) = 12) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 2) by decide), if_neg (show ¬ (((12 : Fin 24)) = 4) by decide), if_neg (show ¬ (((12 : Fin 24)) = 11) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((19 : Fin 24)) = 2) by decide), if_neg (show ¬ (((19 : Fin 24)) = 4) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide)]
    simp only [c12]; push_cast; ring
  by_cases e19 : j = 19
  · subst e19
    simp only [if_true, if_neg (show ¬ (((2 : Fin 24)) = 4) by decide), if_neg (show ¬ (((2 : Fin 24)) = 11) by decide), if_neg (show ¬ (((2 : Fin 24)) = 12) by decide), if_neg (show ¬ (((2 : Fin 24)) = 19) by decide), if_neg (show ¬ (((4 : Fin 24)) = 2) by decide), if_neg (show ¬ (((4 : Fin 24)) = 11) by decide), if_neg (show ¬ (((4 : Fin 24)) = 12) by decide), if_neg (show ¬ (((4 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 2) by decide), if_neg (show ¬ (((11 : Fin 24)) = 4) by decide), if_neg (show ¬ (((11 : Fin 24)) = 12) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 2) by decide), if_neg (show ¬ (((12 : Fin 24)) = 4) by decide), if_neg (show ¬ (((12 : Fin 24)) = 11) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((19 : Fin 24)) = 2) by decide), if_neg (show ¬ (((19 : Fin 24)) = 4) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide)]
    simp only [c19]; push_cast; ring
  simp only [e2, e4, e11, e12, e19, Ne.symm e12, if_false]
  push_cast; ring

noncomputable def realification (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun r c => Fin.addCases
    (fun a => Fin.addCases (fun b => (residual h a b).re)
      (fun b => -(residual h a b).im) c)
    (fun a => Fin.addCases (fun b => (residual h a b).im)
      (fun b => (residual h a b).re) c) r

theorem real_r12 (h : ℝ) (j : Fin (24+24)) : realification h 12 j =
    if j = 2 then c2 h else if j = 4 then c4 h else if j = 11 then c11 h else if j = 12 then c12 h else if j = 19 then c19 h else if j = 25 then 0 else if j = 29 then 0 else if j = 34 then 0 else if j = 39 then 0 else if j = 44 then 0 else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 12 b).re)
    (fun b : Fin 24 => -(residual h 12 b).im) j = _
  fin_cases j <;> norm_num [realification, residual_r12, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

theorem real_r36 (h : ℝ) (j : Fin (24+24)) : realification h 36 j =
    if j = 1 then 0 else if j = 5 then 0 else if j = 10 then 0 else if j = 15 then 0 else if j = 20 then 0 else if j = 26 then c2 h else if j = 28 then c4 h else if j = 35 then c11 h else if j = 36 then c12 h else if j = 43 then c19 h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 12 b).im)
    (fun b : Fin 24 => (residual h 12 b).re) j = _
  fin_cases j <;> norm_num [realification, residual_r12, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

/-! ## The frozen certificate rows 12 and 36 (kernel-decided list identities, all 48 columns). -/

noncomputable def q12_2 (z : ℝ) : ℝ := (6144)*z^3 + (-6144)*z^5 + (-12288)*z^7 + (12288)*z^9 + (6144)*z^11 + (-6144)*z^13
noncomputable def q12_4 (z : ℝ) : ℝ := (-6144)*z^3 + (6144)*z^5 + (12288)*z^7 + (-12288)*z^9 + (-6144)*z^11 + (6144)*z^13
noncomputable def q12_11 (z : ℝ) : ℝ := (-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16
noncomputable def q12_12 (z : ℝ) : ℝ := (297)*z^0 + (7899)*z^2 + (77770)*z^4 + (238485)*z^6 + (334138)*z^8 + (238485)*z^10 + (77770)*z^12 + (7899)*z^14 + (297)*z^16
noncomputable def q12_19 (z : ℝ) : ℝ := (-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16
noncomputable def q36_26 (z : ℝ) : ℝ := (6144)*z^3 + (-6144)*z^5 + (-12288)*z^7 + (12288)*z^9 + (6144)*z^11 + (-6144)*z^13
noncomputable def q36_28 (z : ℝ) : ℝ := (-6144)*z^3 + (6144)*z^5 + (12288)*z^7 + (-12288)*z^9 + (-6144)*z^11 + (6144)*z^13
noncomputable def q36_35 (z : ℝ) : ℝ := (-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16
noncomputable def q36_36 (z : ℝ) : ℝ := (297)*z^0 + (7899)*z^2 + (77770)*z^4 + (238485)*z^6 + (334138)*z^8 + (238485)*z^10 + (77770)*z^12 + (7899)*z^14 + (297)*z^16
noncomputable def q36_43 (z : ℝ) : ℝ := (-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16

theorem q_list12 : ∀ j : Fin (24+24), B557.pget B016.Q016 12 j.val =
    if j = 2 then [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] else if j = 4 then [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] else if j = 11 then [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] else if j = 12 then [297, 0, 7899, 0, 77770, 0, 238485, 0, 334138, 0, 238485, 0, 77770, 0, 7899, 0, 297] else if j = 19 then [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] else if j = 25 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 29 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 34 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 39 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 44 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else [] := by
  decide +kernel

theorem q_list36 : ∀ j : Fin (24+24), B557.pget B016.Q016 36 j.val =
    if j = 1 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 5 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 10 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 15 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 20 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 26 then [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] else if j = 28 then [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] else if j = 35 then [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] else if j = 36 then [297, 0, 7899, 0, 77770, 0, 238485, 0, 334138, 0, 238485, 0, 77770, 0, 7899, 0, 297] else if j = 43 then [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] else [] := by
  decide +kernel

theorem pev_l0 (z : ℝ) : B557.pev [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] z = (-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l1 (z : ℝ) : B557.pev [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] z = (-6144)*z^3 + (6144)*z^5 + (12288)*z^7 + (-12288)*z^9 + (-6144)*z^11 + (6144)*z^13 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l2 (z : ℝ) : B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l3 (z : ℝ) : B557.pev [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] z = (6144)*z^3 + (-6144)*z^5 + (-12288)*z^7 + (12288)*z^9 + (6144)*z^11 + (-6144)*z^13 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l4 (z : ℝ) : B557.pev [297, 0, 7899, 0, 77770, 0, 238485, 0, 334138, 0, 238485, 0, 77770, 0, 7899, 0, 297] z = (297)*z^0 + (7899)*z^2 + (77770)*z^4 + (238485)*z^6 + (334138)*z^8 + (238485)*z^10 + (77770)*z^12 + (7899)*z^14 + (297)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem q_row12 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 12 j.val) z =
    if j = 2 then ((6144)*z^3 + (-6144)*z^5 + (-12288)*z^7 + (12288)*z^9 + (6144)*z^11 + (-6144)*z^13) else if j = 4 then ((-6144)*z^3 + (6144)*z^5 + (12288)*z^7 + (-12288)*z^9 + (-6144)*z^11 + (6144)*z^13) else if j = 11 then ((-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16) else if j = 12 then ((297)*z^0 + (7899)*z^2 + (77770)*z^4 + (238485)*z^6 + (334138)*z^8 + (238485)*z^10 + (77770)*z^12 + (7899)*z^14 + (297)*z^16) else if j = 19 then ((-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16) else if j = 25 then (0) else if j = 29 then (0) else if j = 34 then (0) else if j = 39 then (0) else if j = 44 then (0) else 0 := by
  rw [q_list12]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, B557.pev_nil]

theorem q_row36 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 36 j.val) z =
    if j = 1 then (0) else if j = 5 then (0) else if j = 10 then (0) else if j = 15 then (0) else if j = 20 then (0) else if j = 26 then ((6144)*z^3 + (-6144)*z^5 + (-12288)*z^7 + (12288)*z^9 + (6144)*z^11 + (-6144)*z^13) else if j = 28 then ((-6144)*z^3 + (6144)*z^5 + (12288)*z^7 + (-12288)*z^9 + (-6144)*z^11 + (6144)*z^13) else if j = 35 then ((-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16) else if j = 36 then ((297)*z^0 + (7899)*z^2 + (77770)*z^4 + (238485)*z^6 + (334138)*z^8 + (238485)*z^10 + (77770)*z^12 + (7899)*z^14 + (297)*z^16) else if j = 43 then ((-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16) else 0 := by
  rw [q_list36]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, B557.pev_nil]

noncomputable def scale (z : ℝ) : ℝ := 64 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2

/-- Strict half-angle chart, proved here from the literal p, s, q. -/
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
    scale z * (c2 h) = q12_2 z ∧ scale z * (c4 h) = q12_4 z ∧ scale z * (c11 h) = q12_11 z ∧ scale z * (c12 h) = q12_12 z ∧ scale z * (c19 h) = q12_19 z := by
  intro h
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  have ha : a h = -2 * ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 /
      ((3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2)) := by
    simp only [a, h, hp, hq]
  simp only [c2, c4, c11, c12, c19, ha, hp, hs, hq, h, scale,
    q12_2, q12_4, q12_11, q12_12, q12_19]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem rows_reduced (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin (24 + 24))
    (hi : i.val = 12 ∨ i.val = 36) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2 * z / (1 + z ^ 2)) i j := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := clear_all z hz0 hz1
  rcases hi with hi | hi
  · have he : i = (12 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 12 j.val) z = _
    rw [q_row12, real_r12]
    simp only [mul_ite, mul_zero, e0, e1, e2, e3, e4, q12_2, q12_4, q12_11, q12_12, q12_19, q36_26, q36_28, q36_35, q36_36, q36_43]
  · have he : i = (36 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 36 j.val) z = _
    rw [q_row36, real_r36]
    simp only [mul_ite, mul_zero, e0, e1, e2, e3, e4, q12_2, q12_4, q12_11, q12_12, q12_19, q36_26, q36_28, q36_35, q36_36, q36_43]

theorem literal_tail016_row_12
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 12 ∨ i.val = 36) :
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
  have hR : R4 = residual h := by
    simp only [R4, F4, J4, residual, mode, zero_smul, add_zero]
  have hA : Ar = realification h := by
    simp only [Ar, hR]
    rfl
  rw [hA]
  exact rows_reduced z hz0 hz1 i j hi

end Row12

theorem literal_tail016_row_11
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 11 ∨ i.val = 35) :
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
  exact Row11.literal_tail016_row_11 z hz0 hz1 i j hi

theorem literal_tail016_row_12
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 12 ∨ i.val = 36) :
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
  exact Row12.literal_tail016_row_12 z hz0 hz1 i j hi

end CPhysTail016Rows11_12Clearing240
