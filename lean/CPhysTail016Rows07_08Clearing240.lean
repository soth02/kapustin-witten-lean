import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import K016Cert
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysTail016Rows07_08Clearing240

/-! Row pair 07: ported verbatim from accepted parallel-kw/mw43-s16r07239-627-7a8485/src/CPhysTail016Row07Clearing237.lean (sha256 909390cabc04c7cc3bdbb340376581de308a5f3c276970e21b9f5caa490d2a83); only the namespace
and the final theorem name changed. -/
namespace Row07
open CPhysOutputHermitianSymmetries134 (lift)

/-! Rows 7 and 31 of the realified literal residual against B016.Q016.
Row 31 = natAdd 24 7 reads the same complex row R4 7. Sparse rows are proved from the
literal signed matrices; the meridian numerator row uses the accepted NWF normal form. -/

noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT

theorem mul_row {A B : Mat24} {i : Fin 24} {f : Fin 24 → ℝ}
    (hA : ∀ k, A i k = f k) (j : Fin 24) : (A * B) i j = ∑ k, f k * B k j := by
  rw [Matrix.mul_apply]
  simp only [hA]

theorem tx_r7 : ∀ j : Fin 24, Tx 7 j = (if j = 0 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r7 : ∀ j : Fin 24, Tt 7 j = (if j = 23 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r7 : ∀ j : Fin 24, (Tx + Tt) 7 j = (if j = 0 then (1 : ℝ) else 0) + (if j = 23 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r7, tt_r7]

theorem tx_r0 : ∀ j : Fin 24, Tx 0 j = (if j = 7 then (1 : ℝ) else 0) + (if j = 23 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r0 : ∀ j : Fin 24, Tt 0 j = 0 := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r0 : ∀ j : Fin 24, (Tx + Tt) 0 j = (if j = 7 then (1 : ℝ) else 0) + (if j = 23 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r0, tt_r0]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r23 : ∀ j : Fin 24, Tx 23 j = (if j = 0 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r23 : ∀ j : Fin 24, Tt 23 j = (if j = 7 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r23 : ∀ j : Fin 24, (Tx + Tt) 23 j = (if j = 0 then (1 : ℝ) else 0) + (if j = 7 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r23, tt_r23]

theorem mul_t_t_r7 : ∀ j : Fin 24, ((Tx + Tt) * (Tx + Tt)) 7 j = (if j = 0 then (-1 : ℝ) else 0) + (if j = 7 then (2 : ℝ) else 0) + (if j = 23 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r7]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r0, t_r23]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_t_tt_r7 : ∀ j : Fin 24, ((Tx + Tt) * Tt) 7 j = (if j = 7 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r7]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r0, tt_r23]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tt_t_r7 : ∀ j : Fin 24, (Tt * (Tx + Tt)) 7 j = (if j = 0 then (-1 : ℝ) else 0) + (if j = 7 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r7]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r23]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_r7 : ∀ j : Fin 24, Y 7 j = (if j = 13 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r13 : ∀ j : Fin 24, L 13 j = (if j = 14 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_l_r7 : ∀ j : Fin 24, (Y * L) 7 j = (if j = 14 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r7]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r13]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_r7 : ∀ j : Fin 24, X 7 j = (if j = 16 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r16 : ∀ j : Fin 24, Tx 16 j = (if j = 9 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tx_r7 : ∀ j : Fin 24, (X * Tx) 7 j = (if j = 9 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r7]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r16]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r16 : ∀ j : Fin 24, Tt 16 j = (if j = 14 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tt_r7 : ∀ j : Fin 24, (X * Tt) 7 j = (if j = 14 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r7]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r16]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r14 : ∀ j : Fin 24, Tx 14 j = (if j = 9 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_l_tx_r13 : ∀ j : Fin 24, (L * Tx) 13 j = (if j = 9 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row l_r13]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r14]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r13 : ∀ j : Fin 24, Tx 13 j = (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r18 : ∀ j : Fin 24, L 18 j = 0 := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tx_l_r13 : ∀ j : Fin 24, (Tx * L) 13 j = 0 := by
  intro j
  rw [mul_row tx_r13]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r18]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem sub_mul_l_tx_mul_tx_l_r13 : ∀ j : Fin 24, (L * Tx - Tx * L) 13 j = (if j = 9 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.sub_apply, mul_l_tx_r13, mul_tx_l_r13]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_sub_mul_l_tx_mul_tx_l_r7 : ∀ j : Fin 24, (Y * (L * Tx - Tx * L)) 7 j = (if j = 9 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r7]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, sub_mul_l_tx_mul_tx_l_r13]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_r16 : ∀ j : Fin 24, Y 16 j = (if j = 22 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_y_r7 : ∀ j : Fin 24, (X * Y) 7 j = (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r7]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, y_r16]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r22 : ∀ j : Fin 24, L 22 j = (if j = 23 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_mul_x_y_l_r7 : ∀ j : Fin 24, (X * Y * L) 7 j = (if j = 23 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row mul_x_y_r7]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r22]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tt_tt_r7 : ∀ j : Fin 24, (Tt * Tt) 7 j = (if j = 7 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r7]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r23]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r7 : ∀ j : Fin 24, L 7 j = (if j = 8 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r8 : ∀ j : Fin 24, L 8 j = (if j = 7 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]


theorem nwf (h r : ℝ) : ZPN209.litN h r =
    r ^ 4 • ((Tx + Tt) + (Tx + Tt) * (Tx + Tt)) +
    (r ^ 2 * h ^ 2) • ((4 : ℝ) • Tx + (4 : ℝ) • ((Tx + Tt) * Tt + Tt * (Tx + Tt))) +
    (r * h ^ 3) • ((-(16 / 3 : ℝ)) • (Y * L) + (8 / 3 : ℝ) • (X * Tx) -
      (16 / 3 : ℝ) • (X * Tt) + (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))) +
    h ^ 4 • ((16 / 3 : ℝ) • Tt - (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)) :=
  CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r

theorem n_r7 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 7 j =
    (if j = 7 then 16*h ^ 4 + 8*h ^ 2*r ^ 2 + 2*r ^ 4 else 0) := by
  rw [nwf]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    tx_r7, tt_r7, t_r7, tx_r0, tt_r0, t_r0, tx_r23, tt_r23, t_r23, mul_t_t_r7, mul_t_tt_r7, mul_tt_t_r7, y_r7, l_r13, mul_y_l_r7, x_r7, tx_r16, mul_x_tx_r7, tt_r16, mul_x_tt_r7, tx_r14, mul_l_tx_r13, tx_r13, l_r18, mul_tx_l_r13, sub_mul_l_tx_mul_tx_l_r13, mul_y_sub_mul_l_tx_mul_tx_l_r7, y_r16, mul_x_y_r7, l_r22, mul_mul_x_y_l_r7, mul_tt_tt_r7, l_r7, l_r8]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

/-! ## Gram side: slot 2 has the literal `j`-row `δ₇`, so `G ≠ L` on row 7. -/

theorem slot7 : slot (7 : Fin 24) = 2 := Fin.ext (by simp only [slot]; decide)
theorem fibre7 : fibre (7 : Fin 24) = 1 := Fin.ext (by simp only [fibre]; decide)
theorem slot8 : slot (8 : Fin 24) = 2 := Fin.ext (by simp only [slot]; decide)
theorem fibre8 : fibre (8 : Fin 24) = 2 := Fin.ext (by simp only [fibre]; decide)
theorem slot22 : slot (22 : Fin 24) = 7 := Fin.ext (by simp only [slot]; decide)
theorem fibre22 : fibre (22 : Fin 24) = 1 := Fin.ext (by simp only [fibre]; decide)

theorem j_row2 (c : Fin 8) : KWCPhys363.j 2 c = if c.val = 7 then 1 else 0 := by
  fin_cases c
  · exact KWCPhysFrame007.j_entry2_0.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry2_1.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry2_2.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry2_3.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry2_4.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry2_5.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry2_6.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry2_7.trans (by norm_num)

theorem j_row7 (c : Fin 8) : KWCPhys363.j 7 c = if c.val = 2 then -1 else 0 := by
  fin_cases c
  · exact KWCPhysFrame007.j_entry7_0.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry7_1.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry7_2.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry7_3.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry7_4.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry7_5.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry7_6.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry7_7.trans (by norm_num)

theorem j_col2 (c : Fin 8) : KWCPhys363.j c 2 = if c.val = 7 then -1 else 0 := by
  fin_cases c
  · exact KWCPhysFrame007.j_entry0_2.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry1_2.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry2_2.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry3_2.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry4_2.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry5_2.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry6_2.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry7_2.trans (by norm_num)

theorem l_c7 : ∀ j : Fin 24, L j 7 = (if j = 8 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem g_r7 (k : Fin 24) : G 7 k = (if k = 8 then (-1 : ℝ) else 0) + (if k = 22 then (1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 7) (slot k) * (1 : Mat3) (fibre 7) (fibre k) + L 7 k = _
  rw [slot7, fibre7, j_row2, l_r7 k]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem g_r8 (k : Fin 24) : G 8 k = (if k = 7 then (1 : ℝ) else 0) + (if k = 23 then (1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 8) (slot k) * (1 : Mat3) (fibre 8) (fibre k) + L 8 k = _
  rw [slot8, fibre8, j_row2, l_r8 k]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem g_r22 (k : Fin 24) : G 22 k = (if k = 7 then (-1 : ℝ) else 0) + (if k = 23 then (-1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 22) (slot k) * (1 : Mat3) (fibre 22) (fibre k) + L 22 k = _
  rw [slot22, fibre22, j_row7, l_r22 k]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem g_c7 (k : Fin 24) : G k 7 = (if k = 8 then (1 : ℝ) else 0) + (if k = 22 then (-1 : ℝ) else 0) := by
  change KWCPhys363.j (slot k) (slot 7) * (1 : Mat3) (fibre k) (fibre 7) + L k 7 = _
  rw [slot7, fibre7, j_col2, l_c7 k]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

noncomputable def mode (b : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  ((4 : ℂ) * Complex.I) • 1 + lift (G + b • L)

theorem mode_r7 (b : ℝ) (j : Fin 24) : mode b 7 j =
    (if j = 7 then 4 * Complex.I else 0) + (if j = 8 then ((-(1 + b) : ℝ) : ℂ) else 0) +
      (if j = 22 then ((1 : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r7, l_r7]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_r8 (b : ℝ) (j : Fin 24) : mode b 8 j =
    (if j = 7 then ((1 + b : ℝ) : ℂ) else 0) + (if j = 8 then 4 * Complex.I else 0) +
      (if j = 23 then ((1 : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r8, l_r8]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_r22 (b : ℝ) (j : Fin 24) : mode b 22 j =
    (if j = 7 then ((-1 : ℝ) : ℂ) else 0) + (if j = 22 then 4 * Complex.I else 0) +
      (if j = 23 then ((-(1 + b) : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r22, l_r22]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_c7 (b : ℝ) (k : Fin 24) : mode b k 7 =
    (if k = 7 then 4 * Complex.I else 0) + (if k = 8 then ((1 + b : ℝ) : ℂ) else 0) +
      (if k = 22 then ((-1 : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_c7, l_c7]
  fin_cases k <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_r7 (b : ℝ) (j : Fin 24) :
    ((mode b).conjTranspose * mode b) 7 j =
      (if j = 7 then ((17 + (1 + b) ^ 2 : ℝ) : ℂ) else 0) +
      (if j = 8 then ((8 * (1 + b) : ℝ) : ℂ) * Complex.I else 0) +
      (if j = 22 then ((-8 : ℝ) : ℂ) * Complex.I else 0) +
      (if j = 23 then ((2 * (1 + b) : ℝ) : ℂ) else 0) := by
  have hs : ((mode b).conjTranspose * mode b) 7 j =
      star (4 * Complex.I) * mode b 7 j + star (((1 + b : ℝ) : ℂ)) * mode b 8 j +
        star (((-1 : ℝ) : ℂ)) * mode b 22 j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_c7, star_add,
      apply_ite (star : ℂ → ℂ), star_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hs, mode_r7, mode_r8, mode_r22]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, sq] <;> ring

/-! ## The literal residual and its row 7. -/

noncomputable def residual (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) •
    ((mode (a h)).conjTranspose * mode (a h) -
      (1 / 16 : ℂ) • ((mode 0).conjTranspose * mode 0)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) • 1

noncomputable def dg (h : ℝ) : ℝ :=
  (p h)⁻¹ * (17 + (1 + a h) ^ 2 - 18 / 16) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * (16*h ^ 4 + 8*h ^ 2*s h ^ 2 + 2*s h ^ 4) +
  (1 / (16 * h ^ 2) + 39 / 64)
noncomputable def ei8 (h : ℝ) : ℝ := (p h)⁻¹ * (8 * (1 + a h) - 1 / 2)
noncomputable def ei22 (h : ℝ) : ℝ := (p h)⁻¹ * (-8 + 1 / 2)
noncomputable def c23 (h : ℝ) : ℝ := (p h)⁻¹ * (2 * (1 + a h) - 2 / 16)

theorem residual_r7 (h : ℝ) (j : Fin 24) : residual h 7 j =
    (if j = 7 then (dg h : ℂ) else 0) + (if j = 8 then (ei8 h : ℂ) * Complex.I else 0) + (if j = 22 then (ei22 h : ℂ) * Complex.I else 0) + (if j = 23 then (c23 h : ℂ) else 0) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_r7, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r7, Matrix.one_apply]
  by_cases e7 : j = 7
  · subst e7
    simp only [if_true, if_neg (show ¬ (((7 : Fin 24)) = 8) by decide), if_neg (show ¬ (((7 : Fin 24)) = 22) by decide), if_neg (show ¬ (((7 : Fin 24)) = 23) by decide), if_neg (show ¬ (((8 : Fin 24)) = 7) by decide), if_neg (show ¬ (((8 : Fin 24)) = 22) by decide), if_neg (show ¬ (((8 : Fin 24)) = 23) by decide), if_neg (show ¬ (((22 : Fin 24)) = 7) by decide), if_neg (show ¬ (((22 : Fin 24)) = 8) by decide), if_neg (show ¬ (((22 : Fin 24)) = 23) by decide), if_neg (show ¬ (((23 : Fin 24)) = 7) by decide), if_neg (show ¬ (((23 : Fin 24)) = 8) by decide), if_neg (show ¬ (((23 : Fin 24)) = 22) by decide)]
    simp only [dg]; push_cast; ring
  by_cases e8 : j = 8
  · subst e8
    simp only [if_true, if_neg (show ¬ (((7 : Fin 24)) = 8) by decide), if_neg (show ¬ (((7 : Fin 24)) = 22) by decide), if_neg (show ¬ (((7 : Fin 24)) = 23) by decide), if_neg (show ¬ (((8 : Fin 24)) = 7) by decide), if_neg (show ¬ (((8 : Fin 24)) = 22) by decide), if_neg (show ¬ (((8 : Fin 24)) = 23) by decide), if_neg (show ¬ (((22 : Fin 24)) = 7) by decide), if_neg (show ¬ (((22 : Fin 24)) = 8) by decide), if_neg (show ¬ (((22 : Fin 24)) = 23) by decide), if_neg (show ¬ (((23 : Fin 24)) = 7) by decide), if_neg (show ¬ (((23 : Fin 24)) = 8) by decide), if_neg (show ¬ (((23 : Fin 24)) = 22) by decide)]
    simp only [ei8]; push_cast; ring
  by_cases e22 : j = 22
  · subst e22
    simp only [if_true, if_neg (show ¬ (((7 : Fin 24)) = 8) by decide), if_neg (show ¬ (((7 : Fin 24)) = 22) by decide), if_neg (show ¬ (((7 : Fin 24)) = 23) by decide), if_neg (show ¬ (((8 : Fin 24)) = 7) by decide), if_neg (show ¬ (((8 : Fin 24)) = 22) by decide), if_neg (show ¬ (((8 : Fin 24)) = 23) by decide), if_neg (show ¬ (((22 : Fin 24)) = 7) by decide), if_neg (show ¬ (((22 : Fin 24)) = 8) by decide), if_neg (show ¬ (((22 : Fin 24)) = 23) by decide), if_neg (show ¬ (((23 : Fin 24)) = 7) by decide), if_neg (show ¬ (((23 : Fin 24)) = 8) by decide), if_neg (show ¬ (((23 : Fin 24)) = 22) by decide)]
    simp only [ei22]; push_cast; ring
  by_cases e23 : j = 23
  · subst e23
    simp only [if_true, if_neg (show ¬ (((7 : Fin 24)) = 8) by decide), if_neg (show ¬ (((7 : Fin 24)) = 22) by decide), if_neg (show ¬ (((7 : Fin 24)) = 23) by decide), if_neg (show ¬ (((8 : Fin 24)) = 7) by decide), if_neg (show ¬ (((8 : Fin 24)) = 22) by decide), if_neg (show ¬ (((8 : Fin 24)) = 23) by decide), if_neg (show ¬ (((22 : Fin 24)) = 7) by decide), if_neg (show ¬ (((22 : Fin 24)) = 8) by decide), if_neg (show ¬ (((22 : Fin 24)) = 23) by decide), if_neg (show ¬ (((23 : Fin 24)) = 7) by decide), if_neg (show ¬ (((23 : Fin 24)) = 8) by decide), if_neg (show ¬ (((23 : Fin 24)) = 22) by decide)]
    simp only [c23]; push_cast; ring
  simp only [e7, e8, e22, e23, Ne.symm e7, if_false]
  push_cast; ring

noncomputable def realification (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun r c => Fin.addCases
    (fun a => Fin.addCases (fun b => (residual h a b).re)
      (fun b => -(residual h a b).im) c)
    (fun a => Fin.addCases (fun b => (residual h a b).im)
      (fun b => (residual h a b).re) c) r

theorem real_r7 (h : ℝ) (j : Fin (24+24)) : realification h 7 j =
    if j = 7 then dg h else if j = 23 then c23 h else if j = 32 then -ei8 h else if j = 46 then -ei22 h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 7 b).re)
    (fun b : Fin 24 => -(residual h 7 b).im) j = _
  fin_cases j <;> norm_num [realification, residual_r7, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

theorem real_r31 (h : ℝ) (j : Fin (24+24)) : realification h 31 j =
    if j = 8 then ei8 h else if j = 22 then ei22 h else if j = 31 then dg h else if j = 47 then c23 h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 7 b).im)
    (fun b : Fin 24 => (residual h 7 b).re) j = _
  fin_cases j <;> norm_num [realification, residual_r7, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

/-! ## The frozen certificate rows 7 and 31 (kernel-decided list identities, all 48 columns). -/

noncomputable def q7_7 (z : ℝ) : ℝ := (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16
noncomputable def q7_23 (z : ℝ) : ℝ := (-1224)*z^2 + (1680)*z^4 + (31944)*z^6 + (58080)*z^8 + (31944)*z^10 + (1680)*z^12 + (-1224)*z^14
noncomputable def q7_32 (z : ℝ) : ℝ := (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14
noncomputable def q7_46 (z : ℝ) : ℝ := (4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14
noncomputable def q31_8 (z : ℝ) : ℝ := (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14
noncomputable def q31_22 (z : ℝ) : ℝ := (-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14
noncomputable def q31_31 (z : ℝ) : ℝ := (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16
noncomputable def q31_47 (z : ℝ) : ℝ := (-1224)*z^2 + (1680)*z^4 + (31944)*z^6 + (58080)*z^8 + (31944)*z^10 + (1680)*z^12 + (-1224)*z^14

theorem q_list7 : ∀ j : Fin (24+24), B557.pget B016.Q016 7 j.val =
    if j = 7 then [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] else if j = 23 then [0, 0, -1224, 0, 1680, 0, 31944, 0, 58080, 0, 31944, 0, 1680, 0, -1224, 0, 0] else if j = 32 then [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] else if j = 46 then [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] else [] := by
  decide +kernel

theorem q_list31 : ∀ j : Fin (24+24), B557.pget B016.Q016 31 j.val =
    if j = 8 then [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] else if j = 22 then [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] else if j = 31 then [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] else if j = 47 then [0, 0, -1224, 0, 1680, 0, 31944, 0, 58080, 0, 31944, 0, 1680, 0, -1224, 0, 0] else [] := by
  decide +kernel

theorem pev_l0 (z : ℝ) : B557.pev [0, 0, -1224, 0, 1680, 0, 31944, 0, 58080, 0, 31944, 0, 1680, 0, -1224, 0, 0] z = (-1224)*z^2 + (1680)*z^4 + (31944)*z^6 + (58080)*z^8 + (31944)*z^10 + (1680)*z^12 + (-1224)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l1 (z : ℝ) : B557.pev [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] z = (-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l2 (z : ℝ) : B557.pev [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] z = (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l3 (z : ℝ) : B557.pev [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] z = (4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l4 (z : ℝ) : B557.pev [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] z = (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l5 (z : ℝ) : B557.pev [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] z = (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem q_row7 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 7 j.val) z =
    if j = 7 then ((297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16) else if j = 23 then ((-1224)*z^2 + (1680)*z^4 + (31944)*z^6 + (58080)*z^8 + (31944)*z^10 + (1680)*z^12 + (-1224)*z^14) else if j = 32 then ((4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14) else if j = 46 then ((4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14) else 0 := by
  rw [q_list7]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, pev_l5, B557.pev_nil]

theorem q_row31 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 31 j.val) z =
    if j = 8 then ((-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14) else if j = 22 then ((-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14) else if j = 31 then ((297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16) else if j = 47 then ((-1224)*z^2 + (1680)*z^4 + (31944)*z^6 + (58080)*z^8 + (31944)*z^10 + (1680)*z^12 + (-1224)*z^14) else 0 := by
  rw [q_list31]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, pev_l5, B557.pev_nil]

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
    scale z * (dg h) = q7_7 z ∧ scale z * (c23 h) = q7_23 z ∧ scale z * (-ei8 h) = q7_32 z ∧ scale z * (-ei22 h) = q7_46 z ∧ scale z * (ei8 h) = q31_8 z ∧ scale z * (ei22 h) = q31_22 z := by
  intro h
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  have ha : a h = -2 * ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 /
      ((3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2)) := by
    simp only [a, h, hp, hq]
  simp only [dg, ei8, ei22, c23, ha, hp, hs, hq, h, scale,
    q7_7, q7_23, q7_32, q7_46, q31_8, q31_22]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem rows_reduced (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin (24 + 24))
    (hi : i.val = 7 ∨ i.val = 31) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2 * z / (1 + z ^ 2)) i j := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := clear_all z hz0 hz1
  rcases hi with hi | hi
  · have he : i = (7 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 7 j.val) z = _
    rw [q_row7, real_r7]
    simp only [mul_ite, mul_zero, e0, e1, e2, e3, e4, e5, q7_7, q7_23, q7_32, q7_46, q31_8, q31_22, q31_31, q31_47]
  · have he : i = (31 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 31 j.val) z = _
    rw [q_row31, real_r31]
    simp only [mul_ite, mul_zero, e0, e1, e2, e3, e4, e5, q7_7, q7_23, q7_32, q7_46, q31_8, q31_22, q31_31, q31_47]

theorem row_07_core
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 7 ∨ i.val = 31) :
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

end Row07

/-! Row pair 08: ported verbatim from accepted parallel-kw/mw43-s16r08239-627-7a8485/src/CPhysTail016Row08Clearing237.lean (sha256 31f127f1aee4402d4997a3ab7156034a0b96b304752fb594aeed3dfd95a74143); only the namespace
and the final theorem name changed. -/
namespace Row08
open CPhysOutputHermitianSymmetries134 (lift)

/-! Rows 8 and 32 of the realified literal residual against B016.Q016.
Row 32 = natAdd 24 8 reads the same complex row R4 8. Sparse rows are proved from the
literal signed matrices; the meridian numerator row uses the accepted NWF normal form. -/

noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT

theorem mul_row {A B : Mat24} {i : Fin 24} {f : Fin 24 → ℝ}
    (hA : ∀ k, A i k = f k) (j : Fin 24) : (A * B) i j = ∑ k, f k * B k j := by
  rw [Matrix.mul_apply]
  simp only [hA]

theorem tx_r8 : ∀ j : Fin 24, Tx 8 j = (if j = 3 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r8 : ∀ j : Fin 24, Tt 8 j = (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r8 : ∀ j : Fin 24, (Tx + Tt) 8 j = (if j = 3 then (1 : ℝ) else 0) + (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r8, tt_r8]

theorem tx_r3 : ∀ j : Fin 24, Tx 3 j = (if j = 8 then (1 : ℝ) else 0) + (if j = 22 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r3 : ∀ j : Fin 24, Tt 3 j = 0 := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r3 : ∀ j : Fin 24, (Tx + Tt) 3 j = (if j = 8 then (1 : ℝ) else 0) + (if j = 22 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r3, tt_r3]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r22 : ∀ j : Fin 24, Tx 22 j = (if j = 3 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r22 : ∀ j : Fin 24, Tt 22 j = (if j = 8 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r22 : ∀ j : Fin 24, (Tx + Tt) 22 j = (if j = 3 then (-1 : ℝ) else 0) + (if j = 8 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r22, tt_r22]

theorem mul_t_t_r8 : ∀ j : Fin 24, ((Tx + Tt) * (Tx + Tt)) 8 j = (if j = 3 then (-1 : ℝ) else 0) + (if j = 8 then (2 : ℝ) else 0) + (if j = 22 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r8]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r3, t_r22]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_t_tt_r8 : ∀ j : Fin 24, ((Tx + Tt) * Tt) 8 j = (if j = 8 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r8]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r3, tt_r22]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tt_t_r8 : ∀ j : Fin 24, (Tt * (Tx + Tt)) 8 j = (if j = 3 then (-1 : ℝ) else 0) + (if j = 8 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r8]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r22]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_r8 : ∀ j : Fin 24, Y 8 j = (if j = 14 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r14 : ∀ j : Fin 24, L 14 j = (if j = 13 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_l_r8 : ∀ j : Fin 24, (Y * L) 8 j = (if j = 13 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r8]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r14]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_r8 : ∀ j : Fin 24, X 8 j = (if j = 17 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r17 : ∀ j : Fin 24, Tx 17 j = (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tx_r8 : ∀ j : Fin 24, (X * Tx) 8 j = (if j = 18 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r8]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r17]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r17 : ∀ j : Fin 24, Tt 17 j = (if j = 13 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tt_r8 : ∀ j : Fin 24, (X * Tt) 8 j = (if j = 13 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r8]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r17]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r13 : ∀ j : Fin 24, Tx 13 j = (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_l_tx_r14 : ∀ j : Fin 24, (L * Tx) 14 j = (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row l_r14]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r13]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r14 : ∀ j : Fin 24, Tx 14 j = (if j = 9 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r9 : ∀ j : Fin 24, L 9 j = 0 := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tx_l_r14 : ∀ j : Fin 24, (Tx * L) 14 j = 0 := by
  intro j
  rw [mul_row tx_r14]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r9]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem sub_mul_l_tx_mul_tx_l_r14 : ∀ j : Fin 24, (L * Tx - Tx * L) 14 j = (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.sub_apply, mul_l_tx_r14, mul_tx_l_r14]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_sub_mul_l_tx_mul_tx_l_r8 : ∀ j : Fin 24, (Y * (L * Tx - Tx * L)) 8 j = (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r8]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, sub_mul_l_tx_mul_tx_l_r14]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_r17 : ∀ j : Fin 24, Y 17 j = (if j = 23 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_y_r8 : ∀ j : Fin 24, (X * Y) 8 j = (if j = 23 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r8]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, y_r17]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r23 : ∀ j : Fin 24, L 23 j = (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_mul_x_y_l_r8 : ∀ j : Fin 24, (X * Y * L) 8 j = (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row mul_x_y_r8]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r23]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tt_tt_r8 : ∀ j : Fin 24, (Tt * Tt) 8 j = (if j = 8 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r8]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r22]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r7 : ∀ j : Fin 24, L 7 j = (if j = 8 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r8 : ∀ j : Fin 24, L 8 j = (if j = 7 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]


theorem nwf (h r : ℝ) : ZPN209.litN h r =
    r ^ 4 • ((Tx + Tt) + (Tx + Tt) * (Tx + Tt)) +
    (r ^ 2 * h ^ 2) • ((4 : ℝ) • Tx + (4 : ℝ) • ((Tx + Tt) * Tt + Tt * (Tx + Tt))) +
    (r * h ^ 3) • ((-(16 / 3 : ℝ)) • (Y * L) + (8 / 3 : ℝ) • (X * Tx) -
      (16 / 3 : ℝ) • (X * Tt) + (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))) +
    h ^ 4 • ((16 / 3 : ℝ) • Tt - (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)) :=
  CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r

theorem n_r8 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 8 j =
    (if j = 8 then 16*h ^ 4 + 8*h ^ 2*r ^ 2 + 2*r ^ 4 else 0) := by
  rw [nwf]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    tx_r8, tt_r8, t_r8, tx_r3, tt_r3, t_r3, tx_r22, tt_r22, t_r22, mul_t_t_r8, mul_t_tt_r8, mul_tt_t_r8, y_r8, l_r14, mul_y_l_r8, x_r8, tx_r17, mul_x_tx_r8, tt_r17, mul_x_tt_r8, tx_r13, mul_l_tx_r14, tx_r14, l_r9, mul_tx_l_r14, sub_mul_l_tx_mul_tx_l_r14, mul_y_sub_mul_l_tx_mul_tx_l_r8, y_r17, mul_x_y_r8, l_r23, mul_mul_x_y_l_r8, mul_tt_tt_r8, l_r7, l_r8]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

/-! ## Gram side: row 8 (slot 2, fibre 2) couples through L to 7 and through j(2,7) = 1 to 23. -/

theorem j_row2 (c : Fin 8) : KWCPhys363.j 2 c = if c.val = 7 then 1 else 0 := by
  fin_cases c
  · exact KWCPhysFrame007.j_entry2_0.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry2_1.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry2_2.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry2_3.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry2_4.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry2_5.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry2_6.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry2_7.trans (by norm_num)

theorem j_row7 (c : Fin 8) : KWCPhys363.j 7 c = if c.val = 2 then -1 else 0 := by
  fin_cases c
  · exact KWCPhysFrame007.j_entry7_0.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry7_1.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry7_2.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry7_3.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry7_4.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry7_5.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry7_6.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry7_7.trans (by norm_num)

theorem slot7 : slot (7 : Fin 24) = 2 := Fin.ext (by simp only [slot]; decide)
theorem slot8 : slot (8 : Fin 24) = 2 := Fin.ext (by simp only [slot]; decide)
theorem slot23 : slot (23 : Fin 24) = 7 := Fin.ext (by simp only [slot]; decide)

theorem g_r8 (k : Fin 24) : G 8 k = (if k = 7 then (1 : ℝ) else 0) + (if k = 23 then (1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 8) (slot k) * (1 : Mat3) (fibre 8) (fibre k) + L 8 k = _
  rw [slot8, j_row2, l_r8]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem g_r7 (k : Fin 24) : G 7 k = (if k = 8 then (-1 : ℝ) else 0) + (if k = 22 then (1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 7) (slot k) * (1 : Mat3) (fibre 7) (fibre k) + L 7 k = _
  rw [slot7, j_row2, l_r7]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem g_r23 (k : Fin 24) : G 23 k = (if k = 8 then (-1 : ℝ) else 0) + (if k = 22 then (1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 23) (slot k) * (1 : Mat3) (fibre 23) (fibre k) + L 23 k = _
  rw [slot23, j_row7, l_r23]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem g_c8 (k : Fin 24) : G k 8 = -G 8 k := by
  have hs := congrArg (fun A : Mat24 => A 8 k) KWCPhysFrame007.G_skew
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hs
  exact hs

theorem l_c8 : ∀ j : Fin 24, L j 8 = (if j = 7 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

noncomputable def mode (b : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  ((4 : ℂ) * Complex.I) • 1 + lift (G + b • L)

theorem mode_r8 (b : ℝ) (j : Fin 24) : mode b 8 j =
    (if j = 8 then 4 * Complex.I else 0) + (if j = 7 then ((1 + b : ℝ) : ℂ) else 0) +
      (if j = 23 then ((1 : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r8, l_r8]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_r7 (b : ℝ) (j : Fin 24) : mode b 7 j =
    (if j = 7 then 4 * Complex.I else 0) + (if j = 8 then ((-(1 + b) : ℝ) : ℂ) else 0) +
      (if j = 22 then ((1 : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r7, l_r7]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_r23 (b : ℝ) (j : Fin 24) : mode b 23 j =
    (if j = 23 then 4 * Complex.I else 0) + (if j = 8 then ((-1 : ℝ) : ℂ) else 0) +
      (if j = 22 then ((1 + b : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r23, l_r23]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_c8 (b : ℝ) (k : Fin 24) : mode b k 8 =
    (if k = 8 then 4 * Complex.I else 0) + (if k = 7 then ((-(1 + b) : ℝ) : ℂ) else 0) +
      (if k = 23 then ((-1 : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_c8, g_r8, l_r8, l_c8]
  fin_cases k <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_r8 (b : ℝ) (j : Fin 24) :
    ((mode b).conjTranspose * mode b) 8 j =
      (if j = 8 then ((17 + (1 + b) ^ 2 : ℝ) : ℂ) else 0) +
      (if j = 7 then ((-(8 * (1 + b)) : ℝ) : ℂ) * Complex.I else 0) +
      (if j = 22 then ((-(2 * (1 + b)) : ℝ) : ℂ) else 0) +
      (if j = 23 then ((-8 : ℝ) : ℂ) * Complex.I else 0) := by
  have hs : ((mode b).conjTranspose * mode b) 8 j =
      star (4 * Complex.I) * mode b 8 j + star (((-(1 + b) : ℝ) : ℂ)) * mode b 7 j +
        star (((-1 : ℝ) : ℂ)) * mode b 23 j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_c8, star_add,
      apply_ite (star : ℂ → ℂ), star_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hs, mode_r8, mode_r7, mode_r23]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, sq] <;> ring

/-! ## The literal residual and its row 8. -/

noncomputable def residual (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) •
    ((mode (a h)).conjTranspose * mode (a h) -
      (1 / 16 : ℂ) • ((mode 0).conjTranspose * mode 0)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) • 1

noncomputable def dg (h : ℝ) : ℝ :=
  (p h)⁻¹ * (17 + (1 + a h) ^ 2 - 18 / 16) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * (16*h ^ 4 + 8*h ^ 2*s h ^ 2 + 2*s h ^ 4) +
  (1 / (16 * h ^ 2) + 39 / 64)
noncomputable def ei (h : ℝ) : ℝ := (p h)⁻¹ * (1 / 2 - 8 * (1 + a h))
noncomputable def c22 (h : ℝ) : ℝ := (p h)⁻¹ * (1 / 8 - 2 * (1 + a h))
noncomputable def e23 (h : ℝ) : ℝ := (p h)⁻¹ * (-(15 / 2))

theorem residual_r8 (h : ℝ) (j : Fin 24) : residual h 8 j =
    (if j = 7 then (ei h : ℂ) * Complex.I else 0) + (if j = 8 then (dg h : ℂ) else 0) + (if j = 22 then (c22 h : ℂ) else 0) + (if j = 23 then (e23 h : ℂ) * Complex.I else 0) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_r8, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r8, Matrix.one_apply]
  by_cases e7 : j = 7
  · subst e7
    simp only [if_true, if_neg (show ¬ (((7 : Fin 24)) = 8) by decide), if_neg (show ¬ (((7 : Fin 24)) = 22) by decide), if_neg (show ¬ (((7 : Fin 24)) = 23) by decide), if_neg (show ¬ (((8 : Fin 24)) = 7) by decide), if_neg (show ¬ (((8 : Fin 24)) = 22) by decide), if_neg (show ¬ (((8 : Fin 24)) = 23) by decide), if_neg (show ¬ (((22 : Fin 24)) = 7) by decide), if_neg (show ¬ (((22 : Fin 24)) = 8) by decide), if_neg (show ¬ (((22 : Fin 24)) = 23) by decide), if_neg (show ¬ (((23 : Fin 24)) = 7) by decide), if_neg (show ¬ (((23 : Fin 24)) = 8) by decide), if_neg (show ¬ (((23 : Fin 24)) = 22) by decide)]
    simp only [ei]; push_cast; ring
  by_cases e8 : j = 8
  · subst e8
    simp only [if_true, if_neg (show ¬ (((7 : Fin 24)) = 8) by decide), if_neg (show ¬ (((7 : Fin 24)) = 22) by decide), if_neg (show ¬ (((7 : Fin 24)) = 23) by decide), if_neg (show ¬ (((8 : Fin 24)) = 7) by decide), if_neg (show ¬ (((8 : Fin 24)) = 22) by decide), if_neg (show ¬ (((8 : Fin 24)) = 23) by decide), if_neg (show ¬ (((22 : Fin 24)) = 7) by decide), if_neg (show ¬ (((22 : Fin 24)) = 8) by decide), if_neg (show ¬ (((22 : Fin 24)) = 23) by decide), if_neg (show ¬ (((23 : Fin 24)) = 7) by decide), if_neg (show ¬ (((23 : Fin 24)) = 8) by decide), if_neg (show ¬ (((23 : Fin 24)) = 22) by decide)]
    simp only [dg]; push_cast; ring
  by_cases e22 : j = 22
  · subst e22
    simp only [if_true, if_neg (show ¬ (((7 : Fin 24)) = 8) by decide), if_neg (show ¬ (((7 : Fin 24)) = 22) by decide), if_neg (show ¬ (((7 : Fin 24)) = 23) by decide), if_neg (show ¬ (((8 : Fin 24)) = 7) by decide), if_neg (show ¬ (((8 : Fin 24)) = 22) by decide), if_neg (show ¬ (((8 : Fin 24)) = 23) by decide), if_neg (show ¬ (((22 : Fin 24)) = 7) by decide), if_neg (show ¬ (((22 : Fin 24)) = 8) by decide), if_neg (show ¬ (((22 : Fin 24)) = 23) by decide), if_neg (show ¬ (((23 : Fin 24)) = 7) by decide), if_neg (show ¬ (((23 : Fin 24)) = 8) by decide), if_neg (show ¬ (((23 : Fin 24)) = 22) by decide)]
    simp only [c22]; push_cast; ring
  by_cases e23 : j = 23
  · subst e23
    simp only [if_true, if_neg (show ¬ (((7 : Fin 24)) = 8) by decide), if_neg (show ¬ (((7 : Fin 24)) = 22) by decide), if_neg (show ¬ (((7 : Fin 24)) = 23) by decide), if_neg (show ¬ (((8 : Fin 24)) = 7) by decide), if_neg (show ¬ (((8 : Fin 24)) = 22) by decide), if_neg (show ¬ (((8 : Fin 24)) = 23) by decide), if_neg (show ¬ (((22 : Fin 24)) = 7) by decide), if_neg (show ¬ (((22 : Fin 24)) = 8) by decide), if_neg (show ¬ (((22 : Fin 24)) = 23) by decide), if_neg (show ¬ (((23 : Fin 24)) = 7) by decide), if_neg (show ¬ (((23 : Fin 24)) = 8) by decide), if_neg (show ¬ (((23 : Fin 24)) = 22) by decide)]
    simp only [e23]; push_cast; ring
  simp only [e7, e8, e22, e23, Ne.symm e8, if_false]
  push_cast; ring

noncomputable def realification (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun r c => Fin.addCases
    (fun a => Fin.addCases (fun b => (residual h a b).re)
      (fun b => -(residual h a b).im) c)
    (fun a => Fin.addCases (fun b => (residual h a b).im)
      (fun b => (residual h a b).re) c) r

theorem real_r8 (h : ℝ) (j : Fin (24+24)) : realification h 8 j =
    if j = 8 then dg h else if j = 22 then c22 h else if j = 31 then -ei h else if j = 47 then -e23 h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 8 b).re)
    (fun b : Fin 24 => -(residual h 8 b).im) j = _
  fin_cases j <;> norm_num [realification, residual_r8, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

theorem real_r32 (h : ℝ) (j : Fin (24+24)) : realification h 32 j =
    if j = 7 then ei h else if j = 23 then e23 h else if j = 32 then dg h else if j = 46 then c22 h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 8 b).im)
    (fun b : Fin 24 => (residual h 8 b).re) j = _
  fin_cases j <;> norm_num [realification, residual_r8, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

/-! ## The frozen certificate rows 8 and 32 (kernel-decided list identities, all 48 columns). -/

noncomputable def q8_8 (z : ℝ) : ℝ := (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16
noncomputable def q8_22 (z : ℝ) : ℝ := (1224)*z^2 + (-1680)*z^4 + (-31944)*z^6 + (-58080)*z^8 + (-31944)*z^10 + (-1680)*z^12 + (1224)*z^14
noncomputable def q8_31 (z : ℝ) : ℝ := (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14
noncomputable def q8_47 (z : ℝ) : ℝ := (4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14
noncomputable def q32_7 (z : ℝ) : ℝ := (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14
noncomputable def q32_23 (z : ℝ) : ℝ := (-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14
noncomputable def q32_32 (z : ℝ) : ℝ := (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16
noncomputable def q32_46 (z : ℝ) : ℝ := (1224)*z^2 + (-1680)*z^4 + (-31944)*z^6 + (-58080)*z^8 + (-31944)*z^10 + (-1680)*z^12 + (1224)*z^14

theorem q_list8 : ∀ j : Fin (24+24), B557.pget B016.Q016 8 j.val =
    if j = 8 then [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] else if j = 22 then [0, 0, 1224, 0, -1680, 0, -31944, 0, -58080, 0, -31944, 0, -1680, 0, 1224, 0, 0] else if j = 31 then [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] else if j = 47 then [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] else [] := by
  decide +kernel

theorem q_list32 : ∀ j : Fin (24+24), B557.pget B016.Q016 32 j.val =
    if j = 7 then [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] else if j = 23 then [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] else if j = 32 then [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] else if j = 46 then [0, 0, 1224, 0, -1680, 0, -31944, 0, -58080, 0, -31944, 0, -1680, 0, 1224, 0, 0] else [] := by
  decide +kernel

theorem pev_l0 (z : ℝ) : B557.pev [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] z = (-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l1 (z : ℝ) : B557.pev [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] z = (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l2 (z : ℝ) : B557.pev [0, 0, 1224, 0, -1680, 0, -31944, 0, -58080, 0, -31944, 0, -1680, 0, 1224, 0, 0] z = (1224)*z^2 + (-1680)*z^4 + (-31944)*z^6 + (-58080)*z^8 + (-31944)*z^10 + (-1680)*z^12 + (1224)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l3 (z : ℝ) : B557.pev [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] z = (4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l4 (z : ℝ) : B557.pev [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] z = (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l5 (z : ℝ) : B557.pev [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] z = (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem q_row8 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 8 j.val) z =
    if j = 8 then ((297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16) else if j = 22 then ((1224)*z^2 + (-1680)*z^4 + (-31944)*z^6 + (-58080)*z^8 + (-31944)*z^10 + (-1680)*z^12 + (1224)*z^14) else if j = 31 then ((-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14) else if j = 47 then ((4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14) else 0 := by
  rw [q_list8]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, pev_l5, B557.pev_nil]

theorem q_row32 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 32 j.val) z =
    if j = 7 then ((4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14) else if j = 23 then ((-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14) else if j = 32 then ((297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16) else if j = 46 then ((1224)*z^2 + (-1680)*z^4 + (-31944)*z^6 + (-58080)*z^8 + (-31944)*z^10 + (-1680)*z^12 + (1224)*z^14) else 0 := by
  rw [q_list32]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, pev_l5, B557.pev_nil]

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
    scale z * (dg h) = q8_8 z ∧ scale z * (c22 h) = q8_22 z ∧ scale z * (-ei h) = q8_31 z ∧ scale z * (-e23 h) = q8_47 z ∧ scale z * (ei h) = q32_7 z ∧ scale z * (e23 h) = q32_23 z := by
  intro h
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  have ha : a h = -2 * ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 /
      ((3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2)) := by
    simp only [a, h, hp, hq]
  simp only [dg, ei, c22, e23, ha, hp, hs, hq, h, scale,
    q8_8, q8_22, q8_31, q8_47, q32_7, q32_23]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem rows_reduced (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin (24 + 24))
    (hi : i.val = 8 ∨ i.val = 32) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2 * z / (1 + z ^ 2)) i j := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := clear_all z hz0 hz1
  rcases hi with hi | hi
  · have he : i = (8 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 8 j.val) z = _
    rw [q_row8, real_r8]
    simp only [mul_ite, mul_zero, e0, e1, e2, e3, e4, e5, q8_8, q8_22, q8_31, q8_47, q32_7, q32_23, q32_32, q32_46]
  · have he : i = (32 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 32 j.val) z = _
    rw [q_row32, real_r32]
    simp only [mul_ite, mul_zero, e0, e1, e2, e3, e4, e5, q8_8, q8_22, q8_31, q8_47, q32_7, q32_23, q32_32, q32_46]

theorem row_08_core
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 8 ∨ i.val = 32) :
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

end Row08

theorem literal_tail016_row_07
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 7 ∨ i.val = 31) :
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
        (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Ar i j :=
  Row07.row_07_core z hz0 hz1 i j hi


theorem literal_tail016_row_08
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 8 ∨ i.val = 32) :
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
        (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Ar i j :=
  Row08.row_08_core z hz0 hz1 i j hi

end CPhysTail016Rows07_08Clearing240
