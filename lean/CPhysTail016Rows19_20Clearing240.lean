import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import K016Cert
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysTail016Rows19_20Clearing240

namespace Row19
open CPhysOutputHermitianSymmetries134 (lift)

/-! Rows 19 and 43 of the realified literal residual against B016.Q016.
Row 43 = natAdd 24 19 reads the same complex row R4 19. Sparse rows are proved from the
literal signed matrices; the meridian numerator row uses the accepted NWF normal form. -/

noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT

theorem mul_row {A B : Mat24} {i : Fin 24} {f : Fin 24 → ℝ}
    (hA : ∀ k, A i k = f k) (j : Fin 24) : (A * B) i j = ∑ k, f k * B k j := by
  rw [Matrix.mul_apply]
  simp only [hA]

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

theorem mul_t_t_r19 : ∀ j : Fin 24, ((Tx + Tt) * (Tx + Tt)) 19 j = (if j = 11 then (1 : ℝ) else 0) + (if j = 12 then (-1 : ℝ) else 0) + (if j = 19 then (2 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r19]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r11, t_r12]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_t_tt_r19 : ∀ j : Fin 24, ((Tx + Tt) * Tt) 19 j = (if j = 19 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r19]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r11, tt_r12]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tt_t_r19 : ∀ j : Fin 24, (Tt * (Tx + Tt)) 19 j = (if j = 12 then (-1 : ℝ) else 0) + (if j = 19 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r19]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r11]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_r19 : ∀ j : Fin 24, Y 19 j = (if j = 1 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r1 : ∀ j : Fin 24, L 1 j = (if j = 2 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_l_r19 : ∀ j : Fin 24, (Y * L) 19 j = (if j = 2 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r19]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r1]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_r19 : ∀ j : Fin 24, X 19 j = (if j = 4 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r4 : ∀ j : Fin 24, Tx 4 j = (if j = 21 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tx_r19 : ∀ j : Fin 24, (X * Tx) 19 j = (if j = 21 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r19]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r4]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r4 : ∀ j : Fin 24, Tt 4 j = (if j = 2 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tt_r19 : ∀ j : Fin 24, (X * Tt) 19 j = (if j = 2 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r19]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r4]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r2 : ∀ j : Fin 24, Tx 2 j = (if j = 21 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_l_tx_r1 : ∀ j : Fin 24, (L * Tx) 1 j = (if j = 21 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row l_r1]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r1 : ∀ j : Fin 24, Tx 1 j = (if j = 6 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r6 : ∀ j : Fin 24, L 6 j = 0 := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tx_l_r1 : ∀ j : Fin 24, (Tx * L) 1 j = 0 := by
  intro j
  rw [mul_row tx_r1]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r6]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem sub_mul_l_tx_mul_tx_l_r1 : ∀ j : Fin 24, (L * Tx - Tx * L) 1 j = (if j = 21 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.sub_apply, mul_l_tx_r1, mul_tx_l_r1]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_sub_mul_l_tx_mul_tx_l_r19 : ∀ j : Fin 24, (Y * (L * Tx - Tx * L)) 19 j = (if j = 21 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r19]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, sub_mul_l_tx_mul_tx_l_r1]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_r4 : ∀ j : Fin 24, Y 4 j = (if j = 10 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_y_r19 : ∀ j : Fin 24, (X * Y) 19 j = (if j = 10 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r19]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, y_r4]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r10 : ∀ j : Fin 24, L 10 j = (if j = 11 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_mul_x_y_l_r19 : ∀ j : Fin 24, (X * Y * L) 19 j = (if j = 11 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row mul_x_y_r19]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r10]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tt_tt_r19 : ∀ j : Fin 24, (Tt * Tt) 19 j = (if j = 19 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r19]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r11]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r19 : ∀ j : Fin 24, L 19 j = (if j = 20 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r20 : ∀ j : Fin 24, L 20 j = (if j = 19 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]


theorem nwf (h r : ℝ) : ZPN209.litN h r =
    r ^ 4 • ((Tx + Tt) + (Tx + Tt) * (Tx + Tt)) +
    (r ^ 2 * h ^ 2) • ((4 : ℝ) • Tx + (4 : ℝ) • ((Tx + Tt) * Tt + Tt * (Tx + Tt))) +
    (r * h ^ 3) • ((-(16 / 3 : ℝ)) • (Y * L) + (8 / 3 : ℝ) • (X * Tx) -
      (16 / 3 : ℝ) • (X * Tt) + (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))) +
    h ^ 4 • ((16 / 3 : ℝ) • Tt - (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)) :=
  CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r

theorem n_r19 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 19 j =
    (if j = 2 then 32*h ^ 3*r/3 else 0) +
    (if j = 11 then 32*h ^ 4/3 + 2*r ^ 4 else 0) +
    (if j = 12 then -8*h ^ 2*r ^ 2 - 2*r ^ 4 else 0) +
    (if j = 19 then 16*h ^ 4 + 8*h ^ 2*r ^ 2 + 2*r ^ 4 else 0) := by
  rw [nwf]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    tx_r19, tt_r19, t_r19, tx_r11, tt_r11, t_r11, tx_r12, tt_r12, t_r12, mul_t_t_r19, mul_t_tt_r19, mul_tt_t_r19, y_r19, l_r1, mul_y_l_r19, x_r19, tx_r4, mul_x_tx_r19, tt_r4, mul_x_tt_r19, tx_r2, mul_l_tx_r1, tx_r1, l_r6, mul_tx_l_r1, sub_mul_l_tx_mul_tx_l_r1, mul_y_sub_mul_l_tx_mul_tx_l_r19, y_r4, mul_x_y_r19, l_r10, mul_mul_x_y_l_r19, mul_tt_tt_r19, l_r19, l_r20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

/-! ## Gram side (ported by relabeling 7->19, 8->20, 22->10, 23->11; slot 2->6, 7->3). -/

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

theorem j_col6 (c : Fin 8) : KWCPhys363.j c 6 = if c.val = 3 then -1 else 0 := by
  fin_cases c
  · exact KWCPhysFrame007.j_entry0_6.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry1_6.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry2_6.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry3_6.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry4_6.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry5_6.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry6_6.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry7_6.trans (by norm_num)

theorem slot19 : slot (19 : Fin 24) = 6 := Fin.ext (by simp only [slot]; decide)
theorem fibre19 : fibre (19 : Fin 24) = 1 := Fin.ext (by simp only [fibre]; decide)
theorem slot20 : slot (20 : Fin 24) = 6 := Fin.ext (by simp only [slot]; decide)
theorem fibre20 : fibre (20 : Fin 24) = 2 := Fin.ext (by simp only [fibre]; decide)
theorem slot10 : slot (10 : Fin 24) = 3 := Fin.ext (by simp only [slot]; decide)
theorem fibre10 : fibre (10 : Fin 24) = 1 := Fin.ext (by simp only [fibre]; decide)




theorem l_c19 : ∀ j : Fin 24, L j 19 = (if j = 20 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem g_r19 (k : Fin 24) : G 19 k = (if k = 20 then (-1 : ℝ) else 0) + (if k = 10 then (1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 19) (slot k) * (1 : Mat3) (fibre 19) (fibre k) + L 19 k = _
  rw [slot19, fibre19, j_row6, l_r19 k]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem g_r20 (k : Fin 24) : G 20 k = (if k = 19 then (1 : ℝ) else 0) + (if k = 11 then (1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 20) (slot k) * (1 : Mat3) (fibre 20) (fibre k) + L 20 k = _
  rw [slot20, fibre20, j_row6, l_r20 k]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem g_r10 (k : Fin 24) : G 10 k = (if k = 19 then (-1 : ℝ) else 0) + (if k = 11 then (-1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 10) (slot k) * (1 : Mat3) (fibre 10) (fibre k) + L 10 k = _
  rw [slot10, fibre10, j_row3, l_r10 k]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem g_c19 (k : Fin 24) : G k 19 = (if k = 20 then (1 : ℝ) else 0) + (if k = 10 then (-1 : ℝ) else 0) := by
  change KWCPhys363.j (slot k) (slot 19) * (1 : Mat3) (fibre k) (fibre 19) + L k 19 = _
  rw [slot19, fibre19, j_col6, l_c19 k]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

noncomputable def mode (b : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  ((4 : ℂ) * Complex.I) • 1 + lift (G + b • L)

theorem mode_r19 (b : ℝ) (j : Fin 24) : mode b 19 j =
    (if j = 19 then 4 * Complex.I else 0) + (if j = 20 then ((-(1 + b) : ℝ) : ℂ) else 0) +
      (if j = 10 then ((1 : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r19, l_r19]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_r20 (b : ℝ) (j : Fin 24) : mode b 20 j =
    (if j = 19 then ((1 + b : ℝ) : ℂ) else 0) + (if j = 20 then 4 * Complex.I else 0) +
      (if j = 11 then ((1 : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r20, l_r20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_r10 (b : ℝ) (j : Fin 24) : mode b 10 j =
    (if j = 19 then ((-1 : ℝ) : ℂ) else 0) + (if j = 10 then 4 * Complex.I else 0) +
      (if j = 11 then ((-(1 + b) : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r10, l_r10]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_c19 (b : ℝ) (k : Fin 24) : mode b k 19 =
    (if k = 19 then 4 * Complex.I else 0) + (if k = 20 then ((1 + b : ℝ) : ℂ) else 0) +
      (if k = 10 then ((-1 : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_c19, l_c19]
  fin_cases k <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_r19 (b : ℝ) (j : Fin 24) :
    ((mode b).conjTranspose * mode b) 19 j =
      (if j = 19 then ((17 + (1 + b) ^ 2 : ℝ) : ℂ) else 0) +
      (if j = 20 then ((8 * (1 + b) : ℝ) : ℂ) * Complex.I else 0) +
      (if j = 10 then ((-8 : ℝ) : ℂ) * Complex.I else 0) +
      (if j = 11 then ((2 * (1 + b) : ℝ) : ℂ) else 0) := by
  have hs : ((mode b).conjTranspose * mode b) 19 j =
      star (4 * Complex.I) * mode b 19 j + star (((1 + b : ℝ) : ℂ)) * mode b 20 j +
        star (((-1 : ℝ) : ℂ)) * mode b 10 j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_c19, star_add,
      apply_ite (star : ℂ → ℂ), star_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hs, mode_r19, mode_r20, mode_r10]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, sq] <;> ring

/-! ## The literal residual and its row 19. -/

noncomputable def residual (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) •
    ((mode (a h)).conjTranspose * mode (a h) -
      (1 / 16 : ℂ) • ((mode 0).conjTranspose * mode 0)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) • 1

noncomputable def c2 (h : ℝ) : ℝ :=
  (h ^ 2 * (q h) ^ 2)⁻¹ * (32*h ^ 3*s h/3)
noncomputable def ei10 (h : ℝ) : ℝ := (p h)⁻¹ * (-8 + 1 / 2)
noncomputable def c11 (h : ℝ) : ℝ :=
  (p h)⁻¹ * (2 * (1 + a h) - 2 / 16) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * (32*h ^ 4/3 + 2*s h ^ 4)
noncomputable def c12 (h : ℝ) : ℝ :=
  (h ^ 2 * (q h) ^ 2)⁻¹ * (-8*h ^ 2*s h ^ 2 - 2*s h ^ 4)
noncomputable def c19 (h : ℝ) : ℝ :=
  (p h)⁻¹ * (17 + (1 + a h) ^ 2 - 18 / 16) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * (16*h ^ 4 + 8*h ^ 2*s h ^ 2 + 2*s h ^ 4) +
  (1 / (16 * h ^ 2) + 39 / 64)
noncomputable def ei20 (h : ℝ) : ℝ := (p h)⁻¹ * (8 * (1 + a h) - 1 / 2)

theorem residual_r19 (h : ℝ) (j : Fin 24) : residual h 19 j =
    (if j = 2 then (c2 h : ℂ) else 0) + (if j = 10 then (ei10 h : ℂ) * Complex.I else 0) + (if j = 11 then (c11 h : ℂ) else 0) + (if j = 12 then (c12 h : ℂ) else 0) + (if j = 19 then (c19 h : ℂ) else 0) + (if j = 20 then (ei20 h : ℂ) * Complex.I else 0) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_r19, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r19, Matrix.one_apply]
  by_cases e2 : j = 2
  · subst e2
    simp only [if_true, if_neg (show ¬ (((2 : Fin 24)) = 10) by decide), if_neg (show ¬ (((2 : Fin 24)) = 11) by decide), if_neg (show ¬ (((2 : Fin 24)) = 12) by decide), if_neg (show ¬ (((2 : Fin 24)) = 19) by decide), if_neg (show ¬ (((2 : Fin 24)) = 20) by decide), if_neg (show ¬ (((10 : Fin 24)) = 2) by decide), if_neg (show ¬ (((10 : Fin 24)) = 11) by decide), if_neg (show ¬ (((10 : Fin 24)) = 12) by decide), if_neg (show ¬ (((10 : Fin 24)) = 19) by decide), if_neg (show ¬ (((10 : Fin 24)) = 20) by decide), if_neg (show ¬ (((11 : Fin 24)) = 2) by decide), if_neg (show ¬ (((11 : Fin 24)) = 10) by decide), if_neg (show ¬ (((11 : Fin 24)) = 12) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 20) by decide), if_neg (show ¬ (((12 : Fin 24)) = 2) by decide), if_neg (show ¬ (((12 : Fin 24)) = 10) by decide), if_neg (show ¬ (((12 : Fin 24)) = 11) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 20) by decide), if_neg (show ¬ (((19 : Fin 24)) = 2) by decide), if_neg (show ¬ (((19 : Fin 24)) = 10) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide), if_neg (show ¬ (((19 : Fin 24)) = 20) by decide), if_neg (show ¬ (((20 : Fin 24)) = 2) by decide), if_neg (show ¬ (((20 : Fin 24)) = 10) by decide), if_neg (show ¬ (((20 : Fin 24)) = 11) by decide), if_neg (show ¬ (((20 : Fin 24)) = 12) by decide), if_neg (show ¬ (((20 : Fin 24)) = 19) by decide)]
    simp only [c2]; push_cast; ring
  by_cases e10 : j = 10
  · subst e10
    simp only [if_true, if_neg (show ¬ (((2 : Fin 24)) = 10) by decide), if_neg (show ¬ (((2 : Fin 24)) = 11) by decide), if_neg (show ¬ (((2 : Fin 24)) = 12) by decide), if_neg (show ¬ (((2 : Fin 24)) = 19) by decide), if_neg (show ¬ (((2 : Fin 24)) = 20) by decide), if_neg (show ¬ (((10 : Fin 24)) = 2) by decide), if_neg (show ¬ (((10 : Fin 24)) = 11) by decide), if_neg (show ¬ (((10 : Fin 24)) = 12) by decide), if_neg (show ¬ (((10 : Fin 24)) = 19) by decide), if_neg (show ¬ (((10 : Fin 24)) = 20) by decide), if_neg (show ¬ (((11 : Fin 24)) = 2) by decide), if_neg (show ¬ (((11 : Fin 24)) = 10) by decide), if_neg (show ¬ (((11 : Fin 24)) = 12) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 20) by decide), if_neg (show ¬ (((12 : Fin 24)) = 2) by decide), if_neg (show ¬ (((12 : Fin 24)) = 10) by decide), if_neg (show ¬ (((12 : Fin 24)) = 11) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 20) by decide), if_neg (show ¬ (((19 : Fin 24)) = 2) by decide), if_neg (show ¬ (((19 : Fin 24)) = 10) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide), if_neg (show ¬ (((19 : Fin 24)) = 20) by decide), if_neg (show ¬ (((20 : Fin 24)) = 2) by decide), if_neg (show ¬ (((20 : Fin 24)) = 10) by decide), if_neg (show ¬ (((20 : Fin 24)) = 11) by decide), if_neg (show ¬ (((20 : Fin 24)) = 12) by decide), if_neg (show ¬ (((20 : Fin 24)) = 19) by decide)]
    simp only [ei10]; push_cast; ring
  by_cases e11 : j = 11
  · subst e11
    simp only [if_true, if_neg (show ¬ (((2 : Fin 24)) = 10) by decide), if_neg (show ¬ (((2 : Fin 24)) = 11) by decide), if_neg (show ¬ (((2 : Fin 24)) = 12) by decide), if_neg (show ¬ (((2 : Fin 24)) = 19) by decide), if_neg (show ¬ (((2 : Fin 24)) = 20) by decide), if_neg (show ¬ (((10 : Fin 24)) = 2) by decide), if_neg (show ¬ (((10 : Fin 24)) = 11) by decide), if_neg (show ¬ (((10 : Fin 24)) = 12) by decide), if_neg (show ¬ (((10 : Fin 24)) = 19) by decide), if_neg (show ¬ (((10 : Fin 24)) = 20) by decide), if_neg (show ¬ (((11 : Fin 24)) = 2) by decide), if_neg (show ¬ (((11 : Fin 24)) = 10) by decide), if_neg (show ¬ (((11 : Fin 24)) = 12) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 20) by decide), if_neg (show ¬ (((12 : Fin 24)) = 2) by decide), if_neg (show ¬ (((12 : Fin 24)) = 10) by decide), if_neg (show ¬ (((12 : Fin 24)) = 11) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 20) by decide), if_neg (show ¬ (((19 : Fin 24)) = 2) by decide), if_neg (show ¬ (((19 : Fin 24)) = 10) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide), if_neg (show ¬ (((19 : Fin 24)) = 20) by decide), if_neg (show ¬ (((20 : Fin 24)) = 2) by decide), if_neg (show ¬ (((20 : Fin 24)) = 10) by decide), if_neg (show ¬ (((20 : Fin 24)) = 11) by decide), if_neg (show ¬ (((20 : Fin 24)) = 12) by decide), if_neg (show ¬ (((20 : Fin 24)) = 19) by decide)]
    simp only [c11]; push_cast; ring
  by_cases e12 : j = 12
  · subst e12
    simp only [if_true, if_neg (show ¬ (((2 : Fin 24)) = 10) by decide), if_neg (show ¬ (((2 : Fin 24)) = 11) by decide), if_neg (show ¬ (((2 : Fin 24)) = 12) by decide), if_neg (show ¬ (((2 : Fin 24)) = 19) by decide), if_neg (show ¬ (((2 : Fin 24)) = 20) by decide), if_neg (show ¬ (((10 : Fin 24)) = 2) by decide), if_neg (show ¬ (((10 : Fin 24)) = 11) by decide), if_neg (show ¬ (((10 : Fin 24)) = 12) by decide), if_neg (show ¬ (((10 : Fin 24)) = 19) by decide), if_neg (show ¬ (((10 : Fin 24)) = 20) by decide), if_neg (show ¬ (((11 : Fin 24)) = 2) by decide), if_neg (show ¬ (((11 : Fin 24)) = 10) by decide), if_neg (show ¬ (((11 : Fin 24)) = 12) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 20) by decide), if_neg (show ¬ (((12 : Fin 24)) = 2) by decide), if_neg (show ¬ (((12 : Fin 24)) = 10) by decide), if_neg (show ¬ (((12 : Fin 24)) = 11) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 20) by decide), if_neg (show ¬ (((19 : Fin 24)) = 2) by decide), if_neg (show ¬ (((19 : Fin 24)) = 10) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide), if_neg (show ¬ (((19 : Fin 24)) = 20) by decide), if_neg (show ¬ (((20 : Fin 24)) = 2) by decide), if_neg (show ¬ (((20 : Fin 24)) = 10) by decide), if_neg (show ¬ (((20 : Fin 24)) = 11) by decide), if_neg (show ¬ (((20 : Fin 24)) = 12) by decide), if_neg (show ¬ (((20 : Fin 24)) = 19) by decide)]
    simp only [c12]; push_cast; ring
  by_cases e19 : j = 19
  · subst e19
    simp only [if_true, if_neg (show ¬ (((2 : Fin 24)) = 10) by decide), if_neg (show ¬ (((2 : Fin 24)) = 11) by decide), if_neg (show ¬ (((2 : Fin 24)) = 12) by decide), if_neg (show ¬ (((2 : Fin 24)) = 19) by decide), if_neg (show ¬ (((2 : Fin 24)) = 20) by decide), if_neg (show ¬ (((10 : Fin 24)) = 2) by decide), if_neg (show ¬ (((10 : Fin 24)) = 11) by decide), if_neg (show ¬ (((10 : Fin 24)) = 12) by decide), if_neg (show ¬ (((10 : Fin 24)) = 19) by decide), if_neg (show ¬ (((10 : Fin 24)) = 20) by decide), if_neg (show ¬ (((11 : Fin 24)) = 2) by decide), if_neg (show ¬ (((11 : Fin 24)) = 10) by decide), if_neg (show ¬ (((11 : Fin 24)) = 12) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 20) by decide), if_neg (show ¬ (((12 : Fin 24)) = 2) by decide), if_neg (show ¬ (((12 : Fin 24)) = 10) by decide), if_neg (show ¬ (((12 : Fin 24)) = 11) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 20) by decide), if_neg (show ¬ (((19 : Fin 24)) = 2) by decide), if_neg (show ¬ (((19 : Fin 24)) = 10) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide), if_neg (show ¬ (((19 : Fin 24)) = 20) by decide), if_neg (show ¬ (((20 : Fin 24)) = 2) by decide), if_neg (show ¬ (((20 : Fin 24)) = 10) by decide), if_neg (show ¬ (((20 : Fin 24)) = 11) by decide), if_neg (show ¬ (((20 : Fin 24)) = 12) by decide), if_neg (show ¬ (((20 : Fin 24)) = 19) by decide)]
    simp only [c19]; push_cast; ring
  by_cases e20 : j = 20
  · subst e20
    simp only [if_true, if_neg (show ¬ (((2 : Fin 24)) = 10) by decide), if_neg (show ¬ (((2 : Fin 24)) = 11) by decide), if_neg (show ¬ (((2 : Fin 24)) = 12) by decide), if_neg (show ¬ (((2 : Fin 24)) = 19) by decide), if_neg (show ¬ (((2 : Fin 24)) = 20) by decide), if_neg (show ¬ (((10 : Fin 24)) = 2) by decide), if_neg (show ¬ (((10 : Fin 24)) = 11) by decide), if_neg (show ¬ (((10 : Fin 24)) = 12) by decide), if_neg (show ¬ (((10 : Fin 24)) = 19) by decide), if_neg (show ¬ (((10 : Fin 24)) = 20) by decide), if_neg (show ¬ (((11 : Fin 24)) = 2) by decide), if_neg (show ¬ (((11 : Fin 24)) = 10) by decide), if_neg (show ¬ (((11 : Fin 24)) = 12) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 20) by decide), if_neg (show ¬ (((12 : Fin 24)) = 2) by decide), if_neg (show ¬ (((12 : Fin 24)) = 10) by decide), if_neg (show ¬ (((12 : Fin 24)) = 11) by decide), if_neg (show ¬ (((12 : Fin 24)) = 19) by decide), if_neg (show ¬ (((12 : Fin 24)) = 20) by decide), if_neg (show ¬ (((19 : Fin 24)) = 2) by decide), if_neg (show ¬ (((19 : Fin 24)) = 10) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 12) by decide), if_neg (show ¬ (((19 : Fin 24)) = 20) by decide), if_neg (show ¬ (((20 : Fin 24)) = 2) by decide), if_neg (show ¬ (((20 : Fin 24)) = 10) by decide), if_neg (show ¬ (((20 : Fin 24)) = 11) by decide), if_neg (show ¬ (((20 : Fin 24)) = 12) by decide), if_neg (show ¬ (((20 : Fin 24)) = 19) by decide)]
    simp only [ei20]; push_cast; ring
  simp only [e2, e10, e11, e12, e19, e20, Ne.symm e19, if_false]
  push_cast; ring

noncomputable def realification (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun r c => Fin.addCases
    (fun a => Fin.addCases (fun b => (residual h a b).re)
      (fun b => -(residual h a b).im) c)
    (fun a => Fin.addCases (fun b => (residual h a b).im)
      (fun b => (residual h a b).re) c) r

theorem real_r19 (h : ℝ) (j : Fin (24+24)) : realification h 19 j =
    if j = 2 then c2 h else if j = 4 then 0 else if j = 11 then c11 h else if j = 12 then c12 h else if j = 19 then c19 h else if j = 25 then 0 else if j = 29 then 0 else if j = 34 then -ei10 h else if j = 39 then 0 else if j = 44 then -ei20 h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 19 b).re)
    (fun b : Fin 24 => -(residual h 19 b).im) j = _
  fin_cases j <;> norm_num [realification, residual_r19, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

theorem real_r43 (h : ℝ) (j : Fin (24+24)) : realification h 43 j =
    if j = 1 then 0 else if j = 5 then 0 else if j = 10 then ei10 h else if j = 15 then 0 else if j = 20 then ei20 h else if j = 26 then c2 h else if j = 28 then 0 else if j = 35 then c11 h else if j = 36 then c12 h else if j = 43 then c19 h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 19 b).im)
    (fun b : Fin 24 => (residual h 19 b).re) j = _
  fin_cases j <;> norm_num [realification, residual_r19, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

/-! ## The frozen certificate rows 19 and 43 (kernel-decided list identities, all 48 columns). -/

noncomputable def q19_2 (z : ℝ) : ℝ := (12288)*z^3 + (-12288)*z^5 + (-24576)*z^7 + (24576)*z^9 + (12288)*z^11 + (-12288)*z^13
noncomputable def q19_11 (z : ℝ) : ℝ := (288)*z^0 + (-2376)*z^2 + (27408)*z^4 + (33096)*z^6 + (6048)*z^8 + (33096)*z^10 + (27408)*z^12 + (-2376)*z^14 + (288)*z^16
noncomputable def q19_12 (z : ℝ) : ℝ := (-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16
noncomputable def q19_19 (z : ℝ) : ℝ := (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16
noncomputable def q19_34 (z : ℝ) : ℝ := (4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14
noncomputable def q19_44 (z : ℝ) : ℝ := (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14
noncomputable def q43_10 (z : ℝ) : ℝ := (-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14
noncomputable def q43_20 (z : ℝ) : ℝ := (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14
noncomputable def q43_26 (z : ℝ) : ℝ := (12288)*z^3 + (-12288)*z^5 + (-24576)*z^7 + (24576)*z^9 + (12288)*z^11 + (-12288)*z^13
noncomputable def q43_35 (z : ℝ) : ℝ := (288)*z^0 + (-2376)*z^2 + (27408)*z^4 + (33096)*z^6 + (6048)*z^8 + (33096)*z^10 + (27408)*z^12 + (-2376)*z^14 + (288)*z^16
noncomputable def q43_36 (z : ℝ) : ℝ := (-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16
noncomputable def q43_43 (z : ℝ) : ℝ := (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16

theorem q_list19 : ∀ j : Fin (24+24), B557.pget B016.Q016 19 j.val =
    if j = 2 then [0, 0, 0, 12288, 0, -12288, 0, -24576, 0, 24576, 0, 12288, 0, -12288, 0, 0, 0] else if j = 4 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 11 then [288, 0, -2376, 0, 27408, 0, 33096, 0, 6048, 0, 33096, 0, 27408, 0, -2376, 0, 288] else if j = 12 then [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] else if j = 19 then [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] else if j = 25 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 29 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 34 then [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] else if j = 39 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 44 then [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] else [] := by
  decide +kernel

theorem q_list43 : ∀ j : Fin (24+24), B557.pget B016.Q016 43 j.val =
    if j = 1 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 5 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 10 then [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] else if j = 15 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 20 then [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] else if j = 26 then [0, 0, 0, 12288, 0, -12288, 0, -24576, 0, 24576, 0, 12288, 0, -12288, 0, 0, 0] else if j = 28 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 35 then [288, 0, -2376, 0, 27408, 0, 33096, 0, 6048, 0, 33096, 0, 27408, 0, -2376, 0, 288] else if j = 36 then [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] else if j = 43 then [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] else [] := by
  decide +kernel

theorem pev_l0 (z : ℝ) : B557.pev [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] z = (-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l1 (z : ℝ) : B557.pev [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] z = (-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l2 (z : ℝ) : B557.pev [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] z = (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l3 (z : ℝ) : B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l4 (z : ℝ) : B557.pev [0, 0, 0, 12288, 0, -12288, 0, -24576, 0, 24576, 0, 12288, 0, -12288, 0, 0, 0] z = (12288)*z^3 + (-12288)*z^5 + (-24576)*z^7 + (24576)*z^9 + (12288)*z^11 + (-12288)*z^13 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l5 (z : ℝ) : B557.pev [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] z = (4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l6 (z : ℝ) : B557.pev [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] z = (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l7 (z : ℝ) : B557.pev [288, 0, -2376, 0, 27408, 0, 33096, 0, 6048, 0, 33096, 0, 27408, 0, -2376, 0, 288] z = (288)*z^0 + (-2376)*z^2 + (27408)*z^4 + (33096)*z^6 + (6048)*z^8 + (33096)*z^10 + (27408)*z^12 + (-2376)*z^14 + (288)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l8 (z : ℝ) : B557.pev [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] z = (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem q_row19 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 19 j.val) z =
    if j = 2 then ((12288)*z^3 + (-12288)*z^5 + (-24576)*z^7 + (24576)*z^9 + (12288)*z^11 + (-12288)*z^13) else if j = 4 then (0) else if j = 11 then ((288)*z^0 + (-2376)*z^2 + (27408)*z^4 + (33096)*z^6 + (6048)*z^8 + (33096)*z^10 + (27408)*z^12 + (-2376)*z^14 + (288)*z^16) else if j = 12 then ((-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16) else if j = 19 then ((297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16) else if j = 25 then (0) else if j = 29 then (0) else if j = 34 then ((4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14) else if j = 39 then (0) else if j = 44 then ((4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14) else 0 := by
  rw [q_list19]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, pev_l5, pev_l6, pev_l7, pev_l8, B557.pev_nil]

theorem q_row43 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 43 j.val) z =
    if j = 1 then (0) else if j = 5 then (0) else if j = 10 then ((-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14) else if j = 15 then (0) else if j = 20 then ((-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14) else if j = 26 then ((12288)*z^3 + (-12288)*z^5 + (-24576)*z^7 + (24576)*z^9 + (12288)*z^11 + (-12288)*z^13) else if j = 28 then (0) else if j = 35 then ((288)*z^0 + (-2376)*z^2 + (27408)*z^4 + (33096)*z^6 + (6048)*z^8 + (33096)*z^10 + (27408)*z^12 + (-2376)*z^14 + (288)*z^16) else if j = 36 then ((-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16) else if j = 43 then ((297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16) else 0 := by
  rw [q_list43]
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
    scale z * (c2 h) = q19_2 z ∧ scale z * (c11 h) = q19_11 z ∧ scale z * (c12 h) = q19_12 z ∧ scale z * (c19 h) = q19_19 z ∧ scale z * (-ei10 h) = q19_34 z ∧ scale z * (-ei20 h) = q19_44 z ∧ scale z * (ei10 h) = q43_10 z ∧ scale z * (ei20 h) = q43_20 z := by
  intro h
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  have ha : a h = -2 * ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 /
      ((3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2)) := by
    simp only [a, h, hp, hq]
  simp only [c2, c11, c12, c19, ei10, ei20, ha, hp, hs, hq, h, scale,
    q19_2, q19_11, q19_12, q19_19, q19_34, q19_44, q43_10, q43_20]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem rows_reduced (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin (24 + 24))
    (hi : i.val = 19 ∨ i.val = 43) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2 * z / (1 + z ^ 2)) i j := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := clear_all z hz0 hz1
  rcases hi with hi | hi
  · have he : i = (19 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 19 j.val) z = _
    rw [q_row19, real_r19]
    simp only [mul_ite, mul_zero, e0, e1, e2, e3, e4, e5, e6, e7, q19_2, q19_11, q19_12, q19_19, q19_34, q19_44, q43_10, q43_20, q43_26, q43_35, q43_36, q43_43]
  · have he : i = (43 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 43 j.val) z = _
    rw [q_row43, real_r43]
    simp only [mul_ite, mul_zero, e0, e1, e2, e3, e4, e5, e6, e7, q19_2, q19_11, q19_12, q19_19, q19_34, q19_44, q43_10, q43_20, q43_26, q43_35, q43_36, q43_43]

theorem literal_tail016_row_19
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 19 ∨ i.val = 43) :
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

end Row19

namespace Row20
open CPhysOutputHermitianSymmetries134 (lift)

/-! Rows 20 and 44 of the realified literal residual against B016.Q016.
Row 44 = natAdd 24 20 reads the same complex row R4 20. Sparse rows are proved from the
literal signed matrices; the meridian numerator row uses the accepted NWF normal form. -/

noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT

theorem mul_row {A B : Mat24} {i : Fin 24} {f : Fin 24 → ℝ}
    (hA : ∀ k, A i k = f k) (j : Fin 24) : (A * B) i j = ∑ k, f k * B k j := by
  rw [Matrix.mul_apply]
  simp only [hA]

theorem tx_r20 : ∀ j : Fin 24, Tx 20 j = (if j = 15 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r20 : ∀ j : Fin 24, Tt 20 j = (if j = 10 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r20 : ∀ j : Fin 24, (Tx + Tt) 20 j = (if j = 10 then (-1 : ℝ) else 0) + (if j = 15 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r20, tt_r20]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r10 : ∀ j : Fin 24, Tx 10 j = (if j = 15 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r10 : ∀ j : Fin 24, Tt 10 j = (if j = 20 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r10 : ∀ j : Fin 24, (Tx + Tt) 10 j = (if j = 15 then (1 : ℝ) else 0) + (if j = 20 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r10, tt_r10]

theorem tx_r15 : ∀ j : Fin 24, Tx 15 j = (if j = 10 then (1 : ℝ) else 0) + (if j = 20 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r15 : ∀ j : Fin 24, Tt 15 j = 0 := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r15 : ∀ j : Fin 24, (Tx + Tt) 15 j = (if j = 10 then (1 : ℝ) else 0) + (if j = 20 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r15, tt_r15]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_t_t_r20 : ∀ j : Fin 24, ((Tx + Tt) * (Tx + Tt)) 20 j = (if j = 10 then (-1 : ℝ) else 0) + (if j = 15 then (-1 : ℝ) else 0) + (if j = 20 then (2 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r20]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r10, t_r15]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_t_tt_r20 : ∀ j : Fin 24, ((Tx + Tt) * Tt) 20 j = (if j = 20 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r20]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r10, tt_r15]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tt_t_r20 : ∀ j : Fin 24, (Tt * (Tx + Tt)) 20 j = (if j = 15 then (-1 : ℝ) else 0) + (if j = 20 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r20]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r10]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_r20 : ∀ j : Fin 24, Y 20 j = (if j = 2 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r2 : ∀ j : Fin 24, L 2 j = (if j = 1 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_l_r20 : ∀ j : Fin 24, (Y * L) 20 j = (if j = 1 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r20]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_r20 : ∀ j : Fin 24, X 20 j = (if j = 5 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r5 : ∀ j : Fin 24, Tx 5 j = (if j = 6 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tx_r20 : ∀ j : Fin 24, (X * Tx) 20 j = (if j = 6 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r20]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r5]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r5 : ∀ j : Fin 24, Tt 5 j = (if j = 1 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tt_r20 : ∀ j : Fin 24, (X * Tt) 20 j = (if j = 1 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r20]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r5]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r1 : ∀ j : Fin 24, Tx 1 j = (if j = 6 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_l_tx_r2 : ∀ j : Fin 24, (L * Tx) 2 j = (if j = 6 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row l_r2]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r1]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r2 : ∀ j : Fin 24, Tx 2 j = (if j = 21 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r21 : ∀ j : Fin 24, L 21 j = 0 := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tx_l_r2 : ∀ j : Fin 24, (Tx * L) 2 j = 0 := by
  intro j
  rw [mul_row tx_r2]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r21]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem sub_mul_l_tx_mul_tx_l_r2 : ∀ j : Fin 24, (L * Tx - Tx * L) 2 j = (if j = 6 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.sub_apply, mul_l_tx_r2, mul_tx_l_r2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_sub_mul_l_tx_mul_tx_l_r20 : ∀ j : Fin 24, (Y * (L * Tx - Tx * L)) 20 j = (if j = 6 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r20]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, sub_mul_l_tx_mul_tx_l_r2]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_r5 : ∀ j : Fin 24, Y 5 j = (if j = 11 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_y_r20 : ∀ j : Fin 24, (X * Y) 20 j = (if j = 11 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r20]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, y_r5]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r11 : ∀ j : Fin 24, L 11 j = (if j = 10 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_mul_x_y_l_r20 : ∀ j : Fin 24, (X * Y * L) 20 j = (if j = 10 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row mul_x_y_r20]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r11]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tt_tt_r20 : ∀ j : Fin 24, (Tt * Tt) 20 j = (if j = 20 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r20]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r10]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r20 : ∀ j : Fin 24, L 20 j = (if j = 19 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r19 : ∀ j : Fin 24, L 19 j = (if j = 20 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]


theorem nwf (h r : ℝ) : ZPN209.litN h r =
    r ^ 4 • ((Tx + Tt) + (Tx + Tt) * (Tx + Tt)) +
    (r ^ 2 * h ^ 2) • ((4 : ℝ) • Tx + (4 : ℝ) • ((Tx + Tt) * Tt + Tt * (Tx + Tt))) +
    (r * h ^ 3) • ((-(16 / 3 : ℝ)) • (Y * L) + (8 / 3 : ℝ) • (X * Tx) -
      (16 / 3 : ℝ) • (X * Tt) + (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))) +
    h ^ 4 • ((16 / 3 : ℝ) • Tt - (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)) :=
  CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r

theorem n_r20 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 20 j =
    (if j = 1 then -32*h ^ 3*r/3 else 0) +
    (if j = 10 then -32*h ^ 4/3 - 2*r ^ 4 else 0) +
    (if j = 15 then -8*h ^ 2*r ^ 2 - 2*r ^ 4 else 0) +
    (if j = 20 then 16*h ^ 4 + 8*h ^ 2*r ^ 2 + 2*r ^ 4 else 0) := by
  rw [nwf]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    tx_r20, tt_r20, t_r20, tx_r10, tt_r10, t_r10, tx_r15, tt_r15, t_r15, mul_t_t_r20, mul_t_tt_r20, mul_tt_t_r20, y_r20, l_r2, mul_y_l_r20, x_r20, tx_r5, mul_x_tx_r20, tt_r5, mul_x_tt_r20, tx_r1, mul_l_tx_r2, tx_r2, l_r21, mul_tx_l_r2, sub_mul_l_tx_mul_tx_l_r2, mul_y_sub_mul_l_tx_mul_tx_l_r20, y_r5, mul_x_y_r20, l_r11, mul_mul_x_y_l_r20, mul_tt_tt_r20, l_r20, l_r19]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

/-! ## Gram side (ported by relabeling 7->19, 8->20, 22->10, 23->11; slot 2->6, 7->3). -/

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



theorem slot19 : slot (19 : Fin 24) = 6 := Fin.ext (by simp only [slot]; decide)
theorem slot20 : slot (20 : Fin 24) = 6 := Fin.ext (by simp only [slot]; decide)
theorem slot11 : slot (11 : Fin 24) = 3 := Fin.ext (by simp only [slot]; decide)

theorem g_r20 (k : Fin 24) : G 20 k = (if k = 19 then (1 : ℝ) else 0) + (if k = 11 then (1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 20) (slot k) * (1 : Mat3) (fibre 20) (fibre k) + L 20 k = _
  rw [slot20, j_row6, l_r20]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem g_r19 (k : Fin 24) : G 19 k = (if k = 20 then (-1 : ℝ) else 0) + (if k = 10 then (1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 19) (slot k) * (1 : Mat3) (fibre 19) (fibre k) + L 19 k = _
  rw [slot19, j_row6, l_r19]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem g_r11 (k : Fin 24) : G 11 k = (if k = 20 then (-1 : ℝ) else 0) + (if k = 10 then (1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 11) (slot k) * (1 : Mat3) (fibre 11) (fibre k) + L 11 k = _
  rw [slot11, j_row3, l_r11]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem g_c20 (k : Fin 24) : G k 20 = -G 20 k := by
  have hs := congrArg (fun A : Mat24 => A 20 k) KWCPhysFrame007.G_skew
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hs
  exact hs

theorem l_c20 : ∀ j : Fin 24, L j 20 = (if j = 19 then (-1 : ℝ) else 0) := by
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

theorem mode_r19 (b : ℝ) (j : Fin 24) : mode b 19 j =
    (if j = 19 then 4 * Complex.I else 0) + (if j = 20 then ((-(1 + b) : ℝ) : ℂ) else 0) +
      (if j = 10 then ((1 : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r19, l_r19]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_r11 (b : ℝ) (j : Fin 24) : mode b 11 j =
    (if j = 11 then 4 * Complex.I else 0) + (if j = 20 then ((-1 : ℝ) : ℂ) else 0) +
      (if j = 10 then ((1 + b : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r11, l_r11]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_c20 (b : ℝ) (k : Fin 24) : mode b k 20 =
    (if k = 20 then 4 * Complex.I else 0) + (if k = 19 then ((-(1 + b) : ℝ) : ℂ) else 0) +
      (if k = 11 then ((-1 : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_c20, g_r20, l_r20, l_c20]
  fin_cases k <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_r20 (b : ℝ) (j : Fin 24) :
    ((mode b).conjTranspose * mode b) 20 j =
      (if j = 20 then ((17 + (1 + b) ^ 2 : ℝ) : ℂ) else 0) +
      (if j = 19 then ((-(8 * (1 + b)) : ℝ) : ℂ) * Complex.I else 0) +
      (if j = 10 then ((-(2 * (1 + b)) : ℝ) : ℂ) else 0) +
      (if j = 11 then ((-8 : ℝ) : ℂ) * Complex.I else 0) := by
  have hs : ((mode b).conjTranspose * mode b) 20 j =
      star (4 * Complex.I) * mode b 20 j + star (((-(1 + b) : ℝ) : ℂ)) * mode b 19 j +
        star (((-1 : ℝ) : ℂ)) * mode b 11 j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_c20, star_add,
      apply_ite (star : ℂ → ℂ), star_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hs, mode_r20, mode_r19, mode_r11]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, sq] <;> ring


/-! ## The literal residual and its row 20. -/

noncomputable def residual (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) •
    ((mode (a h)).conjTranspose * mode (a h) -
      (1 / 16 : ℂ) • ((mode 0).conjTranspose * mode 0)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) • 1

noncomputable def c1 (h : ℝ) : ℝ :=
  (h ^ 2 * (q h) ^ 2)⁻¹ * (-32*h ^ 3*s h/3)
noncomputable def c10 (h : ℝ) : ℝ :=
  (p h)⁻¹ * (-(2 * (1 + a h)) + 2 / 16) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * (-32*h ^ 4/3 - 2*s h ^ 4)
noncomputable def ei11 (h : ℝ) : ℝ := (p h)⁻¹ * (-8 + 1 / 2)
noncomputable def c15 (h : ℝ) : ℝ :=
  (h ^ 2 * (q h) ^ 2)⁻¹ * (-8*h ^ 2*s h ^ 2 - 2*s h ^ 4)
noncomputable def ei19 (h : ℝ) : ℝ := (p h)⁻¹ * (-(8 * (1 + a h)) + 1 / 2)
noncomputable def c20 (h : ℝ) : ℝ :=
  (p h)⁻¹ * (17 + (1 + a h) ^ 2 - 18 / 16) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * (16*h ^ 4 + 8*h ^ 2*s h ^ 2 + 2*s h ^ 4) +
  (1 / (16 * h ^ 2) + 39 / 64)

theorem residual_r20 (h : ℝ) (j : Fin 24) : residual h 20 j =
    (if j = 1 then (c1 h : ℂ) else 0) + (if j = 10 then (c10 h : ℂ) else 0) + (if j = 11 then (ei11 h : ℂ) * Complex.I else 0) + (if j = 15 then (c15 h : ℂ) else 0) + (if j = 19 then (ei19 h : ℂ) * Complex.I else 0) + (if j = 20 then (c20 h : ℂ) else 0) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_r20, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r20, Matrix.one_apply]
  by_cases e1 : j = 1
  · subst e1
    simp only [if_true, if_neg (show ¬ (((1 : Fin 24)) = 10) by decide), if_neg (show ¬ (((1 : Fin 24)) = 11) by decide), if_neg (show ¬ (((1 : Fin 24)) = 15) by decide), if_neg (show ¬ (((1 : Fin 24)) = 19) by decide), if_neg (show ¬ (((1 : Fin 24)) = 20) by decide), if_neg (show ¬ (((10 : Fin 24)) = 1) by decide), if_neg (show ¬ (((10 : Fin 24)) = 11) by decide), if_neg (show ¬ (((10 : Fin 24)) = 15) by decide), if_neg (show ¬ (((10 : Fin 24)) = 19) by decide), if_neg (show ¬ (((10 : Fin 24)) = 20) by decide), if_neg (show ¬ (((11 : Fin 24)) = 1) by decide), if_neg (show ¬ (((11 : Fin 24)) = 10) by decide), if_neg (show ¬ (((11 : Fin 24)) = 15) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 20) by decide), if_neg (show ¬ (((15 : Fin 24)) = 1) by decide), if_neg (show ¬ (((15 : Fin 24)) = 10) by decide), if_neg (show ¬ (((15 : Fin 24)) = 11) by decide), if_neg (show ¬ (((15 : Fin 24)) = 19) by decide), if_neg (show ¬ (((15 : Fin 24)) = 20) by decide), if_neg (show ¬ (((19 : Fin 24)) = 1) by decide), if_neg (show ¬ (((19 : Fin 24)) = 10) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 15) by decide), if_neg (show ¬ (((19 : Fin 24)) = 20) by decide), if_neg (show ¬ (((20 : Fin 24)) = 1) by decide), if_neg (show ¬ (((20 : Fin 24)) = 10) by decide), if_neg (show ¬ (((20 : Fin 24)) = 11) by decide), if_neg (show ¬ (((20 : Fin 24)) = 15) by decide), if_neg (show ¬ (((20 : Fin 24)) = 19) by decide)]
    simp only [c1]; push_cast; ring
  by_cases e10 : j = 10
  · subst e10
    simp only [if_true, if_neg (show ¬ (((1 : Fin 24)) = 10) by decide), if_neg (show ¬ (((1 : Fin 24)) = 11) by decide), if_neg (show ¬ (((1 : Fin 24)) = 15) by decide), if_neg (show ¬ (((1 : Fin 24)) = 19) by decide), if_neg (show ¬ (((1 : Fin 24)) = 20) by decide), if_neg (show ¬ (((10 : Fin 24)) = 1) by decide), if_neg (show ¬ (((10 : Fin 24)) = 11) by decide), if_neg (show ¬ (((10 : Fin 24)) = 15) by decide), if_neg (show ¬ (((10 : Fin 24)) = 19) by decide), if_neg (show ¬ (((10 : Fin 24)) = 20) by decide), if_neg (show ¬ (((11 : Fin 24)) = 1) by decide), if_neg (show ¬ (((11 : Fin 24)) = 10) by decide), if_neg (show ¬ (((11 : Fin 24)) = 15) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 20) by decide), if_neg (show ¬ (((15 : Fin 24)) = 1) by decide), if_neg (show ¬ (((15 : Fin 24)) = 10) by decide), if_neg (show ¬ (((15 : Fin 24)) = 11) by decide), if_neg (show ¬ (((15 : Fin 24)) = 19) by decide), if_neg (show ¬ (((15 : Fin 24)) = 20) by decide), if_neg (show ¬ (((19 : Fin 24)) = 1) by decide), if_neg (show ¬ (((19 : Fin 24)) = 10) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 15) by decide), if_neg (show ¬ (((19 : Fin 24)) = 20) by decide), if_neg (show ¬ (((20 : Fin 24)) = 1) by decide), if_neg (show ¬ (((20 : Fin 24)) = 10) by decide), if_neg (show ¬ (((20 : Fin 24)) = 11) by decide), if_neg (show ¬ (((20 : Fin 24)) = 15) by decide), if_neg (show ¬ (((20 : Fin 24)) = 19) by decide)]
    simp only [c10]; push_cast; ring
  by_cases e11 : j = 11
  · subst e11
    simp only [if_true, if_neg (show ¬ (((1 : Fin 24)) = 10) by decide), if_neg (show ¬ (((1 : Fin 24)) = 11) by decide), if_neg (show ¬ (((1 : Fin 24)) = 15) by decide), if_neg (show ¬ (((1 : Fin 24)) = 19) by decide), if_neg (show ¬ (((1 : Fin 24)) = 20) by decide), if_neg (show ¬ (((10 : Fin 24)) = 1) by decide), if_neg (show ¬ (((10 : Fin 24)) = 11) by decide), if_neg (show ¬ (((10 : Fin 24)) = 15) by decide), if_neg (show ¬ (((10 : Fin 24)) = 19) by decide), if_neg (show ¬ (((10 : Fin 24)) = 20) by decide), if_neg (show ¬ (((11 : Fin 24)) = 1) by decide), if_neg (show ¬ (((11 : Fin 24)) = 10) by decide), if_neg (show ¬ (((11 : Fin 24)) = 15) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 20) by decide), if_neg (show ¬ (((15 : Fin 24)) = 1) by decide), if_neg (show ¬ (((15 : Fin 24)) = 10) by decide), if_neg (show ¬ (((15 : Fin 24)) = 11) by decide), if_neg (show ¬ (((15 : Fin 24)) = 19) by decide), if_neg (show ¬ (((15 : Fin 24)) = 20) by decide), if_neg (show ¬ (((19 : Fin 24)) = 1) by decide), if_neg (show ¬ (((19 : Fin 24)) = 10) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 15) by decide), if_neg (show ¬ (((19 : Fin 24)) = 20) by decide), if_neg (show ¬ (((20 : Fin 24)) = 1) by decide), if_neg (show ¬ (((20 : Fin 24)) = 10) by decide), if_neg (show ¬ (((20 : Fin 24)) = 11) by decide), if_neg (show ¬ (((20 : Fin 24)) = 15) by decide), if_neg (show ¬ (((20 : Fin 24)) = 19) by decide)]
    simp only [ei11]; push_cast; ring
  by_cases e15 : j = 15
  · subst e15
    simp only [if_true, if_neg (show ¬ (((1 : Fin 24)) = 10) by decide), if_neg (show ¬ (((1 : Fin 24)) = 11) by decide), if_neg (show ¬ (((1 : Fin 24)) = 15) by decide), if_neg (show ¬ (((1 : Fin 24)) = 19) by decide), if_neg (show ¬ (((1 : Fin 24)) = 20) by decide), if_neg (show ¬ (((10 : Fin 24)) = 1) by decide), if_neg (show ¬ (((10 : Fin 24)) = 11) by decide), if_neg (show ¬ (((10 : Fin 24)) = 15) by decide), if_neg (show ¬ (((10 : Fin 24)) = 19) by decide), if_neg (show ¬ (((10 : Fin 24)) = 20) by decide), if_neg (show ¬ (((11 : Fin 24)) = 1) by decide), if_neg (show ¬ (((11 : Fin 24)) = 10) by decide), if_neg (show ¬ (((11 : Fin 24)) = 15) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 20) by decide), if_neg (show ¬ (((15 : Fin 24)) = 1) by decide), if_neg (show ¬ (((15 : Fin 24)) = 10) by decide), if_neg (show ¬ (((15 : Fin 24)) = 11) by decide), if_neg (show ¬ (((15 : Fin 24)) = 19) by decide), if_neg (show ¬ (((15 : Fin 24)) = 20) by decide), if_neg (show ¬ (((19 : Fin 24)) = 1) by decide), if_neg (show ¬ (((19 : Fin 24)) = 10) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 15) by decide), if_neg (show ¬ (((19 : Fin 24)) = 20) by decide), if_neg (show ¬ (((20 : Fin 24)) = 1) by decide), if_neg (show ¬ (((20 : Fin 24)) = 10) by decide), if_neg (show ¬ (((20 : Fin 24)) = 11) by decide), if_neg (show ¬ (((20 : Fin 24)) = 15) by decide), if_neg (show ¬ (((20 : Fin 24)) = 19) by decide)]
    simp only [c15]; push_cast; ring
  by_cases e19 : j = 19
  · subst e19
    simp only [if_true, if_neg (show ¬ (((1 : Fin 24)) = 10) by decide), if_neg (show ¬ (((1 : Fin 24)) = 11) by decide), if_neg (show ¬ (((1 : Fin 24)) = 15) by decide), if_neg (show ¬ (((1 : Fin 24)) = 19) by decide), if_neg (show ¬ (((1 : Fin 24)) = 20) by decide), if_neg (show ¬ (((10 : Fin 24)) = 1) by decide), if_neg (show ¬ (((10 : Fin 24)) = 11) by decide), if_neg (show ¬ (((10 : Fin 24)) = 15) by decide), if_neg (show ¬ (((10 : Fin 24)) = 19) by decide), if_neg (show ¬ (((10 : Fin 24)) = 20) by decide), if_neg (show ¬ (((11 : Fin 24)) = 1) by decide), if_neg (show ¬ (((11 : Fin 24)) = 10) by decide), if_neg (show ¬ (((11 : Fin 24)) = 15) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 20) by decide), if_neg (show ¬ (((15 : Fin 24)) = 1) by decide), if_neg (show ¬ (((15 : Fin 24)) = 10) by decide), if_neg (show ¬ (((15 : Fin 24)) = 11) by decide), if_neg (show ¬ (((15 : Fin 24)) = 19) by decide), if_neg (show ¬ (((15 : Fin 24)) = 20) by decide), if_neg (show ¬ (((19 : Fin 24)) = 1) by decide), if_neg (show ¬ (((19 : Fin 24)) = 10) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 15) by decide), if_neg (show ¬ (((19 : Fin 24)) = 20) by decide), if_neg (show ¬ (((20 : Fin 24)) = 1) by decide), if_neg (show ¬ (((20 : Fin 24)) = 10) by decide), if_neg (show ¬ (((20 : Fin 24)) = 11) by decide), if_neg (show ¬ (((20 : Fin 24)) = 15) by decide), if_neg (show ¬ (((20 : Fin 24)) = 19) by decide)]
    simp only [ei19]; push_cast; ring
  by_cases e20 : j = 20
  · subst e20
    simp only [if_true, if_neg (show ¬ (((1 : Fin 24)) = 10) by decide), if_neg (show ¬ (((1 : Fin 24)) = 11) by decide), if_neg (show ¬ (((1 : Fin 24)) = 15) by decide), if_neg (show ¬ (((1 : Fin 24)) = 19) by decide), if_neg (show ¬ (((1 : Fin 24)) = 20) by decide), if_neg (show ¬ (((10 : Fin 24)) = 1) by decide), if_neg (show ¬ (((10 : Fin 24)) = 11) by decide), if_neg (show ¬ (((10 : Fin 24)) = 15) by decide), if_neg (show ¬ (((10 : Fin 24)) = 19) by decide), if_neg (show ¬ (((10 : Fin 24)) = 20) by decide), if_neg (show ¬ (((11 : Fin 24)) = 1) by decide), if_neg (show ¬ (((11 : Fin 24)) = 10) by decide), if_neg (show ¬ (((11 : Fin 24)) = 15) by decide), if_neg (show ¬ (((11 : Fin 24)) = 19) by decide), if_neg (show ¬ (((11 : Fin 24)) = 20) by decide), if_neg (show ¬ (((15 : Fin 24)) = 1) by decide), if_neg (show ¬ (((15 : Fin 24)) = 10) by decide), if_neg (show ¬ (((15 : Fin 24)) = 11) by decide), if_neg (show ¬ (((15 : Fin 24)) = 19) by decide), if_neg (show ¬ (((15 : Fin 24)) = 20) by decide), if_neg (show ¬ (((19 : Fin 24)) = 1) by decide), if_neg (show ¬ (((19 : Fin 24)) = 10) by decide), if_neg (show ¬ (((19 : Fin 24)) = 11) by decide), if_neg (show ¬ (((19 : Fin 24)) = 15) by decide), if_neg (show ¬ (((19 : Fin 24)) = 20) by decide), if_neg (show ¬ (((20 : Fin 24)) = 1) by decide), if_neg (show ¬ (((20 : Fin 24)) = 10) by decide), if_neg (show ¬ (((20 : Fin 24)) = 11) by decide), if_neg (show ¬ (((20 : Fin 24)) = 15) by decide), if_neg (show ¬ (((20 : Fin 24)) = 19) by decide)]
    simp only [c20]; push_cast; ring
  simp only [e1, e10, e11, e15, e19, e20, Ne.symm e20, if_false]
  push_cast; ring

noncomputable def realification (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun r c => Fin.addCases
    (fun a => Fin.addCases (fun b => (residual h a b).re)
      (fun b => -(residual h a b).im) c)
    (fun a => Fin.addCases (fun b => (residual h a b).im)
      (fun b => (residual h a b).re) c) r

theorem real_r20 (h : ℝ) (j : Fin (24+24)) : realification h 20 j =
    if j = 1 then c1 h else if j = 5 then 0 else if j = 10 then c10 h else if j = 15 then c15 h else if j = 20 then c20 h else if j = 26 then 0 else if j = 28 then 0 else if j = 35 then -ei11 h else if j = 36 then 0 else if j = 43 then -ei19 h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 20 b).re)
    (fun b : Fin 24 => -(residual h 20 b).im) j = _
  fin_cases j <;> norm_num [realification, residual_r20, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

theorem real_r44 (h : ℝ) (j : Fin (24+24)) : realification h 44 j =
    if j = 2 then 0 else if j = 4 then 0 else if j = 11 then ei11 h else if j = 12 then 0 else if j = 19 then ei19 h else if j = 25 then c1 h else if j = 29 then 0 else if j = 34 then c10 h else if j = 39 then c15 h else if j = 44 then c20 h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 20 b).im)
    (fun b : Fin 24 => (residual h 20 b).re) j = _
  fin_cases j <;> norm_num [realification, residual_r20, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

/-! ## The frozen certificate rows 20 and 44 (kernel-decided list identities, all 48 columns). -/

noncomputable def q20_1 (z : ℝ) : ℝ := (-12288)*z^3 + (12288)*z^5 + (24576)*z^7 + (-24576)*z^9 + (-12288)*z^11 + (12288)*z^13
noncomputable def q20_10 (z : ℝ) : ℝ := (-288)*z^0 + (2376)*z^2 + (-27408)*z^4 + (-33096)*z^6 + (-6048)*z^8 + (-33096)*z^10 + (-27408)*z^12 + (2376)*z^14 + (-288)*z^16
noncomputable def q20_15 (z : ℝ) : ℝ := (-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16
noncomputable def q20_20 (z : ℝ) : ℝ := (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16
noncomputable def q20_35 (z : ℝ) : ℝ := (4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14
noncomputable def q20_43 (z : ℝ) : ℝ := (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14
noncomputable def q44_11 (z : ℝ) : ℝ := (-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14
noncomputable def q44_19 (z : ℝ) : ℝ := (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14
noncomputable def q44_25 (z : ℝ) : ℝ := (-12288)*z^3 + (12288)*z^5 + (24576)*z^7 + (-24576)*z^9 + (-12288)*z^11 + (12288)*z^13
noncomputable def q44_34 (z : ℝ) : ℝ := (-288)*z^0 + (2376)*z^2 + (-27408)*z^4 + (-33096)*z^6 + (-6048)*z^8 + (-33096)*z^10 + (-27408)*z^12 + (2376)*z^14 + (-288)*z^16
noncomputable def q44_39 (z : ℝ) : ℝ := (-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16
noncomputable def q44_44 (z : ℝ) : ℝ := (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16

theorem q_list20 : ∀ j : Fin (24+24), B557.pget B016.Q016 20 j.val =
    if j = 1 then [0, 0, 0, -12288, 0, 12288, 0, 24576, 0, -24576, 0, -12288, 0, 12288, 0, 0, 0] else if j = 5 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 10 then [-288, 0, 2376, 0, -27408, 0, -33096, 0, -6048, 0, -33096, 0, -27408, 0, 2376, 0, -288] else if j = 15 then [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] else if j = 20 then [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] else if j = 26 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 28 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 35 then [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] else if j = 36 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 43 then [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] else [] := by
  decide +kernel

theorem q_list44 : ∀ j : Fin (24+24), B557.pget B016.Q016 44 j.val =
    if j = 2 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 4 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 11 then [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] else if j = 12 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 19 then [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] else if j = 25 then [0, 0, 0, -12288, 0, 12288, 0, 24576, 0, -24576, 0, -12288, 0, 12288, 0, 0, 0] else if j = 29 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 34 then [-288, 0, 2376, 0, -27408, 0, -33096, 0, -6048, 0, -33096, 0, -27408, 0, 2376, 0, -288] else if j = 39 then [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] else if j = 44 then [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] else [] := by
  decide +kernel

theorem pev_l0 (z : ℝ) : B557.pev [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288] z = (-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l1 (z : ℝ) : B557.pev [-288, 0, 2376, 0, -27408, 0, -33096, 0, -6048, 0, -33096, 0, -27408, 0, 2376, 0, -288] z = (-288)*z^0 + (2376)*z^2 + (-27408)*z^4 + (-33096)*z^6 + (-6048)*z^8 + (-33096)*z^10 + (-27408)*z^12 + (2376)*z^14 + (-288)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l2 (z : ℝ) : B557.pev [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] z = (-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l3 (z : ℝ) : B557.pev [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] z = (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l4 (z : ℝ) : B557.pev [0, 0, 0, -12288, 0, 12288, 0, 24576, 0, -24576, 0, -12288, 0, 12288, 0, 0, 0] z = (-12288)*z^3 + (12288)*z^5 + (24576)*z^7 + (-24576)*z^9 + (-12288)*z^11 + (12288)*z^13 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l5 (z : ℝ) : B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l6 (z : ℝ) : B557.pev [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] z = (4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l7 (z : ℝ) : B557.pev [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] z = (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l8 (z : ℝ) : B557.pev [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] z = (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem q_row20 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 20 j.val) z =
    if j = 1 then ((-12288)*z^3 + (12288)*z^5 + (24576)*z^7 + (-24576)*z^9 + (-12288)*z^11 + (12288)*z^13) else if j = 5 then (0) else if j = 10 then ((-288)*z^0 + (2376)*z^2 + (-27408)*z^4 + (-33096)*z^6 + (-6048)*z^8 + (-33096)*z^10 + (-27408)*z^12 + (2376)*z^14 + (-288)*z^16) else if j = 15 then ((-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16) else if j = 20 then ((297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16) else if j = 26 then (0) else if j = 28 then (0) else if j = 35 then ((4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14) else if j = 36 then (0) else if j = 43 then ((-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14) else 0 := by
  rw [q_list20]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, pev_l5, pev_l6, pev_l7, pev_l8, B557.pev_nil]

theorem q_row44 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 44 j.val) z =
    if j = 2 then (0) else if j = 4 then (0) else if j = 11 then ((-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14) else if j = 12 then (0) else if j = 19 then ((4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14) else if j = 25 then ((-12288)*z^3 + (12288)*z^5 + (24576)*z^7 + (-24576)*z^9 + (-12288)*z^11 + (12288)*z^13) else if j = 29 then (0) else if j = 34 then ((-288)*z^0 + (2376)*z^2 + (-27408)*z^4 + (-33096)*z^6 + (-6048)*z^8 + (-33096)*z^10 + (-27408)*z^12 + (2376)*z^14 + (-288)*z^16) else if j = 39 then ((-288)*z^0 + (-3456)*z^2 + (8064)*z^4 + (3456)*z^6 + (-15552)*z^8 + (3456)*z^10 + (8064)*z^12 + (-3456)*z^14 + (-288)*z^16) else if j = 44 then ((297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16) else 0 := by
  rw [q_list44]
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
    scale z * (c1 h) = q20_1 z ∧ scale z * (c10 h) = q20_10 z ∧ scale z * (c15 h) = q20_15 z ∧ scale z * (c20 h) = q20_20 z ∧ scale z * (-ei11 h) = q20_35 z ∧ scale z * (-ei19 h) = q20_43 z ∧ scale z * (ei11 h) = q44_11 z ∧ scale z * (ei19 h) = q44_19 z := by
  intro h
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  have ha : a h = -2 * ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 /
      ((3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2)) := by
    simp only [a, h, hp, hq]
  simp only [c1, c10, c15, c20, ei11, ei19, ha, hp, hs, hq, h, scale,
    q20_1, q20_10, q20_15, q20_20, q20_35, q20_43, q44_11, q44_19]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem rows_reduced (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin (24 + 24))
    (hi : i.val = 20 ∨ i.val = 44) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2 * z / (1 + z ^ 2)) i j := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := clear_all z hz0 hz1
  rcases hi with hi | hi
  · have he : i = (20 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 20 j.val) z = _
    rw [q_row20, real_r20]
    simp only [mul_ite, mul_zero, e0, e1, e2, e3, e4, e5, e6, e7, q20_1, q20_10, q20_15, q20_20, q20_35, q20_43, q44_11, q44_19, q44_25, q44_34, q44_39, q44_44]
  · have he : i = (44 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 44 j.val) z = _
    rw [q_row44, real_r44]
    simp only [mul_ite, mul_zero, e0, e1, e2, e3, e4, e5, e6, e7, q20_1, q20_10, q20_15, q20_20, q20_35, q20_43, q44_11, q44_19, q44_25, q44_34, q44_39, q44_44]

theorem literal_tail016_row_20
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 20 ∨ i.val = 44) :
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

end Row20

theorem literal_tail016_row_19
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 19 ∨ i.val = 43) :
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
  exact Row19.literal_tail016_row_19 z hz0 hz1 i j hi

theorem literal_tail016_row_20
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 20 ∨ i.val = 44) :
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
  exact Row20.literal_tail016_row_20 z hz0 hz1 i j hi

end CPhysTail016Rows19_20Clearing240
