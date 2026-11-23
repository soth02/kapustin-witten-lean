import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import K016Cert
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysTail016Rows17_18Clearing240
open CPhysOutputHermitianSymmetries134 (lift)

noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT

theorem mul_row {A B : Mat24} {i : Fin 24} {f : Fin 24 → ℝ}
    (hA : ∀ k, A i k = f k) (j : Fin 24) : (A * B) i j = ∑ k, f k * B k j := by
  rw [Matrix.mul_apply]
  simp only [hA]

theorem nwf (h r : ℝ) : ZPN209.litN h r =
    r ^ 4 • ((Tx + Tt) + (Tx + Tt) * (Tx + Tt)) +
    (r ^ 2 * h ^ 2) • ((4 : ℝ) • Tx + (4 : ℝ) • ((Tx + Tt) * Tt + Tt * (Tx + Tt))) +
    (r * h ^ 3) • ((-(16 / 3 : ℝ)) • (Y * L) + (8 / 3 : ℝ) • (X * Tx) -
      (16 / 3 : ℝ) • (X * Tt) + (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))) +
    h ^ 4 • ((16 / 3 : ℝ) • Tt - (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)) :=
  CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r

theorem Tx_row17 : ∀ j : Fin 24, Tx 17 j = (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row17 : ∀ j : Fin 24, Tt 17 j = (if j = 13 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row17 : ∀ j : Fin 24, (Tx + Tt) 17 j = (if j = 13 then (1 : ℝ) else 0) + (if j = 18 then (1 : ℝ) else 0) := by
  intro j

  rw [Matrix.add_apply, Tx_row17, Tt_row17]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row13 : ∀ j : Fin 24, Tx 13 j = (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row13 : ∀ j : Fin 24, Tt 13 j = (if j = 17 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row13 : ∀ j : Fin 24, (Tx + Tt) 13 j = (if j = 17 then (1 : ℝ) else 0) + (if j = 18 then (1 : ℝ) else 0) := by
  intro j

  rw [Matrix.add_apply, Tx_row13, Tt_row13]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row18 : ∀ j : Fin 24, Tx 18 j = (if j = 13 then (1 : ℝ) else 0) + (if j = 17 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row18 : ∀ j : Fin 24, Tt 18 j = (0 : ℝ) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row18 : ∀ j : Fin 24, (Tx + Tt) 18 j = (if j = 13 then (1 : ℝ) else 0) + (if j = 17 then (1 : ℝ) else 0) := by
  intro j

  rw [Matrix.add_apply, Tx_row18, Tt_row18]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TT_row17 : ∀ j : Fin 24, ((Tx + Tt) * (Tx + Tt)) 17 j = (if j = 13 then (1 : ℝ) else 0) + (if j = 17 then (2 : ℝ) else 0) + (if j = 18 then (1 : ℝ) else 0) := by
  intro j

  rw [mul_row T_row17]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, T_row13, T_row18]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TTt_row17 : ∀ j : Fin 24, ((Tx + Tt) * Tt) 17 j = (if j = 17 then (1 : ℝ) else 0) := by
  intro j

  rw [mul_row T_row17]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Tt_row13, Tt_row18]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TtT_row17 : ∀ j : Fin 24, (Tt * (Tx + Tt)) 17 j = (if j = 17 then (1 : ℝ) else 0) + (if j = 18 then (1 : ℝ) else 0) := by
  intro j

  rw [mul_row Tt_row17]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, T_row13]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row17 : ∀ j : Fin 24, Y 17 j = (if j = 23 then ((-1) : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row23 : ∀ j : Fin 24, L 23 j = (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem YL_row17 : ∀ j : Fin 24, (Y * L) 17 j = (if j = 22 then ((-1) : ℝ) else 0) := by
  intro j

  rw [mul_row Y_row17]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, L_row23]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row17 : ∀ j : Fin 24, X 17 j = (if j = 8 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [X, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row8 : ∀ j : Fin 24, Tx 8 j = (if j = 3 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XTx_row17 : ∀ j : Fin 24, (X * Tx) 17 j = (if j = 3 then (1 : ℝ) else 0) := by
  intro j

  rw [mul_row X_row17]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Tx_row8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row8 : ∀ j : Fin 24, Tt 8 j = (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XTt_row17 : ∀ j : Fin 24, (X * Tt) 17 j = (if j = 22 then (1 : ℝ) else 0) := by
  intro j

  rw [mul_row X_row17]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Tt_row8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row22 : ∀ j : Fin 24, Tx 22 j = (if j = 3 then ((-1) : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem LTx_row23 : ∀ j : Fin 24, (L * Tx) 23 j = (if j = 3 then ((-1) : ℝ) else 0) := by
  intro j

  rw [mul_row L_row23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Tx_row22]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row23 : ∀ j : Fin 24, Tx 23 j = (if j = 0 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row0 : ∀ j : Fin 24, L 0 j = (0 : ℝ) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TxL_row23 : ∀ j : Fin 24, (Tx * L) 23 j = (0 : ℝ) := by
  intro j

  rw [mul_row Tx_row23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, L_row0]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem comm_row23 : ∀ j : Fin 24, ((L * Tx) - (Tx * L)) 23 j = (if j = 3 then ((-1) : ℝ) else 0) := by
  intro j

  rw [Matrix.sub_apply, LTx_row23, TxL_row23]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Ycomm_row17 : ∀ j : Fin 24, (Y * ((L * Tx) - (Tx * L))) 17 j = (if j = 3 then (1 : ℝ) else 0) := by
  intro j

  rw [mul_row Y_row17]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, comm_row23]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row8 : ∀ j : Fin 24, Y 8 j = (if j = 14 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XY_row17 : ∀ j : Fin 24, (X * Y) 17 j = (if j = 14 then (1 : ℝ) else 0) := by
  intro j

  rw [mul_row X_row17]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Y_row8]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row14 : ∀ j : Fin 24, L 14 j = (if j = 13 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XYL_row17 : ∀ j : Fin 24, ((X * Y) * L) 17 j = (if j = 13 then (1 : ℝ) else 0) := by
  intro j

  rw [mul_row XY_row17]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, L_row14]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TtTt_row17 : ∀ j : Fin 24, (Tt * Tt) 17 j = (if j = 17 then (1 : ℝ) else 0) := by
  intro j

  rw [mul_row Tt_row17]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Tt_row13]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem n_r17 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 17 j = (if j = 3 then (((16 / 3) * (h ^ 3) * r) : ℝ) else 0) + (if j = 13 then ((2 * (r ^ 4)) : ℝ) else 0) + (if j = 17 then (((2 * (r ^ 4)) + (8 * (h ^ 2) * (r ^ 2)) + (16 * (h ^ 4))) : ℝ) else 0) + (if j = 18 then (((2 * (r ^ 4)) + (8 * (h ^ 2) * (r ^ 2))) : ℝ) else 0) := by
  rw [nwf]
  simp only [Tx_row17, Tt_row17, T_row17, TT_row17, TTt_row17, TtT_row17, YL_row17, XTx_row17, XTt_row17, Ycomm_row17, XYL_row17, TtTt_row17, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem TT_row18 : ∀ j : Fin 24, ((Tx + Tt) * (Tx + Tt)) 18 j = (if j = 13 then (1 : ℝ) else 0) + (if j = 17 then (1 : ℝ) else 0) + (if j = 18 then (2 : ℝ) else 0) := by
  intro j

  rw [mul_row T_row18]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, T_row13, T_row17]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TTt_row18 : ∀ j : Fin 24, ((Tx + Tt) * Tt) 18 j = (if j = 13 then (1 : ℝ) else 0) + (if j = 17 then (1 : ℝ) else 0) := by
  intro j

  rw [mul_row T_row18]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Tt_row13, Tt_row17]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TtT_row18 : ∀ j : Fin 24, (Tt * (Tx + Tt)) 18 j = (0 : ℝ) := by
  intro j

  rw [mul_row Tt_row18]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row18 : ∀ j : Fin 24, Y 18 j = (if j = 0 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem YL_row18 : ∀ j : Fin 24, (Y * L) 18 j = (0 : ℝ) := by
  intro j

  rw [mul_row Y_row18]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, L_row0]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row18 : ∀ j : Fin 24, X 18 j = (if j = 3 then ((-1) : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [X, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row3 : ∀ j : Fin 24, Tx 3 j = (if j = 8 then (1 : ℝ) else 0) + (if j = 22 then ((-1) : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XTx_row18 : ∀ j : Fin 24, (X * Tx) 18 j = (if j = 8 then ((-1) : ℝ) else 0) + (if j = 22 then (1 : ℝ) else 0) := by
  intro j

  rw [mul_row X_row18]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Tx_row3]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row3 : ∀ j : Fin 24, Tt 3 j = (0 : ℝ) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XTt_row18 : ∀ j : Fin 24, (X * Tt) 18 j = (0 : ℝ) := by
  intro j

  rw [mul_row X_row18]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Tt_row3]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem LTx_row0 : ∀ j : Fin 24, (L * Tx) 0 j = (0 : ℝ) := by
  intro j

  rw [mul_row L_row0]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row0 : ∀ j : Fin 24, Tx 0 j = (if j = 7 then (1 : ℝ) else 0) + (if j = 23 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row7 : ∀ j : Fin 24, L 7 j = (if j = 8 then ((-1) : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TxL_row0 : ∀ j : Fin 24, (Tx * L) 0 j = (if j = 8 then ((-1) : ℝ) else 0) + (if j = 22 then (1 : ℝ) else 0) := by
  intro j

  rw [mul_row Tx_row0]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, L_row7, L_row23]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem comm_row0 : ∀ j : Fin 24, ((L * Tx) - (Tx * L)) 0 j = (if j = 8 then (1 : ℝ) else 0) + (if j = 22 then ((-1) : ℝ) else 0) := by
  intro j

  rw [Matrix.sub_apply, LTx_row0, TxL_row0]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Ycomm_row18 : ∀ j : Fin 24, (Y * ((L * Tx) - (Tx * L))) 18 j = (if j = 8 then (1 : ℝ) else 0) + (if j = 22 then ((-1) : ℝ) else 0) := by
  intro j

  rw [mul_row Y_row18]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, comm_row0]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row3 : ∀ j : Fin 24, Y 3 j = (if j = 9 then ((-1) : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XY_row18 : ∀ j : Fin 24, (X * Y) 18 j = (if j = 9 then (1 : ℝ) else 0) := by
  intro j

  rw [mul_row X_row18]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Y_row3]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row9 : ∀ j : Fin 24, L 9 j = (0 : ℝ) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XYL_row18 : ∀ j : Fin 24, ((X * Y) * L) 18 j = (0 : ℝ) := by
  intro j

  rw [mul_row XY_row18]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, L_row9]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TtTt_row18 : ∀ j : Fin 24, (Tt * Tt) 18 j = (0 : ℝ) := by
  intro j

  rw [mul_row Tt_row18]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]

  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem n_r18 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 18 j = (if j = 13 then (((2 * (r ^ 4)) + (8 * (h ^ 2) * (r ^ 2))) : ℝ) else 0) + (if j = 17 then (((2 * (r ^ 4)) + (8 * (h ^ 2) * (r ^ 2))) : ℝ) else 0) + (if j = 18 then ((2 * (r ^ 4)) : ℝ) else 0) := by
  rw [nwf]
  simp only [Tx_row18, Tt_row18, T_row18, TT_row18, TTt_row18, TtT_row18, YL_row18, XTx_row18, XTt_row18, Ycomm_row18, XYL_row18, TtTt_row18, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

noncomputable def mode (b : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  ((4 : ℂ) * Complex.I) • 1 + lift (G + b • L)

theorem j_r5 : ∀ m : Fin 8, KWCPhys363.j 5 m = (0 : ℝ) := by
  intro m
  fin_cases m
  exacts [KWCPhysFrame007.j_entry5_0, KWCPhysFrame007.j_entry5_1, KWCPhysFrame007.j_entry5_2, KWCPhysFrame007.j_entry5_3, KWCPhysFrame007.j_entry5_4, KWCPhysFrame007.j_entry5_5, KWCPhysFrame007.j_entry5_6, KWCPhysFrame007.j_entry5_7]

theorem G_row16 : ∀ j : Fin 24, G 16 j = (if j = 17 then ((-1) : ℝ) else 0) := by
  intro j
  have hi : slot (16 : Fin 24) = (5 : Fin 8) := rfl
  simp only [G, L, Matrix.add_apply, kr, hi, j_r5]
  fin_cases j <;> norm_num [slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row16 : ∀ j : Fin 24, L 16 j = (if j = 17 then ((-1) : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mode_r16 (b : ℝ) (j : Fin 24) : mode b 16 j = (if j = 16 then ((4 : ℝ) : ℂ) * Complex.I else 0) + (if j = 17 then ((((-1) + ((-1) * b)) : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.one_apply, G_row16, L_row16]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem G_row17 : ∀ j : Fin 24, G 17 j = (if j = 16 then (1 : ℝ) else 0) := by
  intro j
  have hi : slot (17 : Fin 24) = (5 : Fin 8) := rfl
  simp only [G, L, Matrix.add_apply, kr, hi, j_r5]
  fin_cases j <;> norm_num [slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row17 : ∀ j : Fin 24, L 17 j = (if j = 16 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mode_r17 (b : ℝ) (j : Fin 24) : mode b 17 j = (if j = 16 then (((1 + (1 * b)) : ℝ) : ℂ) else 0) + (if j = 17 then ((4 : ℝ) : ℂ) * Complex.I else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.one_apply, G_row17, L_row17]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem g_c17 (k : Fin 24) : G k 17 = -G 17 k := by
  exact congrArg (fun A : Mat24 => A 17 k) KWCPhysFrame007.G_skew

theorem l_c17 (k : Fin 24) : L k 17 = -L 17 k := by
  exact congrArg (fun A : Mat24 => A 17 k) KWCPhysFrame007.L_skew

theorem mode_c17 (b : ℝ) (k : Fin 24) : mode b k 17 = (if k = 16 then ((((-1) + ((-1) * b)) : ℝ) : ℂ) else 0) + (if k = 17 then ((4 : ℝ) : ℂ) * Complex.I else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.one_apply, g_c17, l_c17, G_row17, L_row17]
  fin_cases k <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_r17 (b : ℝ) (j : Fin 24) : ((mode b).conjTranspose * mode b) 17 j = (if j = 16 then ((((-8) + ((-8) * b)) : ℝ) : ℂ) * Complex.I else 0) + (if j = 17 then (((17 + (2 * b) + (1 * (b ^ 2))) : ℝ) : ℂ) else 0) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_c17, star_add, apply_ite (star : ℂ → ℂ), star_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, mode_r16, mode_r17]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, sq] <;> ring

theorem j_r3 : ∀ m : Fin 8, KWCPhys363.j 3 m = (if m = 6 then ((-1) : ℝ) else 0) := by
  intro m
  fin_cases m
  exacts [KWCPhysFrame007.j_entry3_0, KWCPhysFrame007.j_entry3_1, KWCPhysFrame007.j_entry3_2, KWCPhysFrame007.j_entry3_3, KWCPhysFrame007.j_entry3_4, KWCPhysFrame007.j_entry3_5, KWCPhysFrame007.j_entry3_6, KWCPhysFrame007.j_entry3_7]

theorem G_row9 : ∀ j : Fin 24, G 9 j = (if j = 18 then ((-1) : ℝ) else 0) := by
  intro j
  have hi : slot (9 : Fin 24) = (3 : Fin 8) := rfl
  simp only [G, L, Matrix.add_apply, kr, hi, j_r3]
  fin_cases j <;> norm_num [slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mode_r9 (b : ℝ) (j : Fin 24) : mode b 9 j = (if j = 9 then ((4 : ℝ) : ℂ) * Complex.I else 0) + (if j = 18 then (((-1) : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.one_apply, G_row9, L_row9]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem j_r6 : ∀ m : Fin 8, KWCPhys363.j 6 m = (if m = 3 then (1 : ℝ) else 0) := by
  intro m
  fin_cases m
  exacts [KWCPhysFrame007.j_entry6_0, KWCPhysFrame007.j_entry6_1, KWCPhysFrame007.j_entry6_2, KWCPhysFrame007.j_entry6_3, KWCPhysFrame007.j_entry6_4, KWCPhysFrame007.j_entry6_5, KWCPhysFrame007.j_entry6_6, KWCPhysFrame007.j_entry6_7]

theorem G_row18 : ∀ j : Fin 24, G 18 j = (if j = 9 then (1 : ℝ) else 0) := by
  intro j
  have hi : slot (18 : Fin 24) = (6 : Fin 8) := rfl
  simp only [G, L, Matrix.add_apply, kr, hi, j_r6]
  fin_cases j <;> norm_num [slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row18 : ∀ j : Fin 24, L 18 j = (0 : ℝ) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, Kmat0, Kmat1, Kmat2, Nx, Nw, adXf, adYf, adT, signedMatrix, L, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mode_r18 (b : ℝ) (j : Fin 24) : mode b 18 j = (if j = 9 then ((1 : ℝ) : ℂ) else 0) + (if j = 18 then ((4 : ℝ) : ℂ) * Complex.I else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.one_apply, G_row18, L_row18]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem g_c18 (k : Fin 24) : G k 18 = -G 18 k := by
  exact congrArg (fun A : Mat24 => A 18 k) KWCPhysFrame007.G_skew

theorem l_c18 (k : Fin 24) : L k 18 = -L 18 k := by
  exact congrArg (fun A : Mat24 => A 18 k) KWCPhysFrame007.L_skew

theorem mode_c18 (b : ℝ) (k : Fin 24) : mode b k 18 = (if k = 9 then (((-1) : ℝ) : ℂ) else 0) + (if k = 18 then ((4 : ℝ) : ℂ) * Complex.I else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.one_apply, g_c18, l_c18, G_row18, L_row18]
  fin_cases k <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_r18 (b : ℝ) (j : Fin 24) : ((mode b).conjTranspose * mode b) 18 j = (if j = 9 then (((-8) : ℝ) : ℂ) * Complex.I else 0) + (if j = 18 then ((17 : ℝ) : ℂ) else 0) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_c18, star_add, apply_ite (star : ℂ → ℂ), star_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, mode_r9, mode_r18]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, sq] <;> ring

noncomputable def residual (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) •
    ((mode (a h)).conjTranspose * mode (a h) -
      (1 / 16 : ℂ) • ((mode 0).conjTranspose * mode 0)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) • 1

noncomputable def v17_3_re (h : ℝ) : ℝ := (p h)⁻¹ * (0 - 0 / 16) + (h ^ 2 * (q h) ^ 2)⁻¹ * ((16 / 3) * (h ^ 3) * s h)

noncomputable def v17_13_re (h : ℝ) : ℝ := (p h)⁻¹ * (0 - 0 / 16) + (h ^ 2 * (q h) ^ 2)⁻¹ * (2 * (s h ^ 4))

noncomputable def v17_16_im (h : ℝ) : ℝ := (p h)⁻¹ * (((-8) + ((-8) * a h)) - (-8) / 16) + (h ^ 2 * (q h) ^ 2)⁻¹ * 0

noncomputable def v17_17_re (h : ℝ) : ℝ := (p h)⁻¹ * ((17 + (2 * a h) + (1 * (a h ^ 2))) - 17 / 16) + (h ^ 2 * (q h) ^ 2)⁻¹ * ((2 * (s h ^ 4)) + (8 * (h ^ 2) * (s h ^ 2)) + (16 * (h ^ 4))) + (1 / (16 * h ^ 2) + 39 / 64)

noncomputable def v17_18_re (h : ℝ) : ℝ := (p h)⁻¹ * (0 - 0 / 16) + (h ^ 2 * (q h) ^ 2)⁻¹ * ((2 * (s h ^ 4)) + (8 * (h ^ 2) * (s h ^ 2)))

theorem residual_entry_17_3 (h : ℝ) : residual h 17 3 = (v17_3_re h : ℂ) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_r17, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r17, Matrix.one_apply]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, v17_3_re, v17_13_re, v17_16_im, v17_17_re, v17_18_re] <;> push_cast <;> ring

theorem residual_entry_17_13 (h : ℝ) : residual h 17 13 = (v17_13_re h : ℂ) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_r17, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r17, Matrix.one_apply]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, v17_3_re, v17_13_re, v17_16_im, v17_17_re, v17_18_re] <;> push_cast <;> ring

theorem residual_entry_17_16 (h : ℝ) : residual h 17 16 = (v17_16_im h : ℂ) * Complex.I := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_r17, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r17, Matrix.one_apply]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, v17_3_re, v17_13_re, v17_16_im, v17_17_re, v17_18_re] <;> push_cast <;> ring

theorem residual_entry_17_17 (h : ℝ) : residual h 17 17 = (v17_17_re h : ℂ) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_r17, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r17, Matrix.one_apply]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, v17_3_re, v17_13_re, v17_16_im, v17_17_re, v17_18_re] <;> push_cast <;> ring

theorem residual_entry_17_18 (h : ℝ) : residual h 17 18 = (v17_18_re h : ℂ) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_r17, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r17, Matrix.one_apply]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, v17_3_re, v17_13_re, v17_16_im, v17_17_re, v17_18_re] <;> push_cast <;> ring

theorem residual_exterior_17 (h : ℝ) (j : Fin 24) (e3 : j ≠ 3) (e13 : j ≠ 13) (e16 : j ≠ 16) (e17 : j ≠ 17) (e18 : j ≠ 18) : residual h 17 j = 0 := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_r17, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r17, Matrix.one_apply, e3, e13, e16, e17, e18, Ne.symm e17, if_false]
  push_cast
  ring

theorem residual_r17 (h : ℝ) (j : Fin 24) : residual h 17 j = (if j = 3 then (v17_3_re h : ℂ) else 0) + (if j = 13 then (v17_13_re h : ℂ) else 0) + (if j = 16 then (v17_16_im h : ℂ) * Complex.I else 0) + (if j = 17 then (v17_17_re h : ℂ) else 0) + (if j = 18 then (v17_18_re h : ℂ) else 0) := by

  by_cases e3 : j = 3
  · subst j
    rw [residual_entry_17_3]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  by_cases e13 : j = 13
  · subst j
    rw [residual_entry_17_13]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  by_cases e16 : j = 16
  · subst j
    rw [residual_entry_17_16]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  by_cases e17 : j = 17
  · subst j
    rw [residual_entry_17_17]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  by_cases e18 : j = 18
  · subst j
    rw [residual_entry_17_18]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  rw [residual_exterior_17 h j e3 e13 e16 e17 e18]
  simp only [e3, e13, e16, e17, e18, if_false, add_zero]

noncomputable def v18_9_im (h : ℝ) : ℝ := (p h)⁻¹ * ((-8) - (-8) / 16) + (h ^ 2 * (q h) ^ 2)⁻¹ * 0

noncomputable def v18_13_re (h : ℝ) : ℝ := (p h)⁻¹ * (0 - 0 / 16) + (h ^ 2 * (q h) ^ 2)⁻¹ * ((2 * (s h ^ 4)) + (8 * (h ^ 2) * (s h ^ 2)))

noncomputable def v18_17_re (h : ℝ) : ℝ := (p h)⁻¹ * (0 - 0 / 16) + (h ^ 2 * (q h) ^ 2)⁻¹ * ((2 * (s h ^ 4)) + (8 * (h ^ 2) * (s h ^ 2)))

noncomputable def v18_18_re (h : ℝ) : ℝ := (p h)⁻¹ * (17 - 17 / 16) + (h ^ 2 * (q h) ^ 2)⁻¹ * (2 * (s h ^ 4)) + (1 / (16 * h ^ 2) + 39 / 64)

theorem residual_entry_18_9 (h : ℝ) : residual h 18 9 = (v18_9_im h : ℂ) * Complex.I := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_r18, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r18, Matrix.one_apply]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, v18_9_im, v18_13_re, v18_17_re, v18_18_re] <;> push_cast <;> ring

theorem residual_entry_18_13 (h : ℝ) : residual h 18 13 = (v18_13_re h : ℂ) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_r18, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r18, Matrix.one_apply]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, v18_9_im, v18_13_re, v18_17_re, v18_18_re] <;> push_cast <;> ring

theorem residual_entry_18_17 (h : ℝ) : residual h 18 17 = (v18_17_re h : ℂ) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_r18, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r18, Matrix.one_apply]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, v18_9_im, v18_13_re, v18_17_re, v18_18_re] <;> push_cast <;> ring

theorem residual_entry_18_18 (h : ℝ) : residual h 18 18 = (v18_18_re h : ℂ) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_r18, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r18, Matrix.one_apply]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, v18_9_im, v18_13_re, v18_17_re, v18_18_re] <;> push_cast <;> ring

theorem residual_exterior_18 (h : ℝ) (j : Fin 24) (e9 : j ≠ 9) (e13 : j ≠ 13) (e17 : j ≠ 17) (e18 : j ≠ 18) : residual h 18 j = 0 := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_r18, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r18, Matrix.one_apply, e9, e13, e17, e18, Ne.symm e18, if_false]
  push_cast
  ring

theorem residual_r18 (h : ℝ) (j : Fin 24) : residual h 18 j = (if j = 9 then (v18_9_im h : ℂ) * Complex.I else 0) + (if j = 13 then (v18_13_re h : ℂ) else 0) + (if j = 17 then (v18_17_re h : ℂ) else 0) + (if j = 18 then (v18_18_re h : ℂ) else 0) := by

  by_cases e9 : j = 9
  · subst j
    rw [residual_entry_18_9]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  by_cases e13 : j = 13
  · subst j
    rw [residual_entry_18_13]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  by_cases e17 : j = 17
  · subst j
    rw [residual_entry_18_17]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  by_cases e18 : j = 18
  · subst j
    rw [residual_entry_18_18]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  rw [residual_exterior_18 h j e9 e13 e17 e18]
  simp only [e9, e13, e17, e18, if_false, add_zero]

noncomputable def realification (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun r c => Fin.addCases
    (fun a => Fin.addCases (fun b => (residual h a b).re) (fun b => -(residual h a b).im) c)
    (fun a => Fin.addCases (fun b => (residual h a b).im) (fun b => (residual h a b).re) c) r

theorem real_r17 (h : ℝ) (j : Fin (24+24)) : realification h 17 j = if j = 3 then v17_3_re h else if j = 13 then v17_13_re h else if j = 17 then v17_17_re h else if j = 18 then v17_18_re h else if j = 40 then -v17_16_im h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 17 b).re) (fun b : Fin 24 => -(residual h 17 b).im) j = _
  fin_cases j <;> norm_num [residual_r17, Fin.addCases, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem real_r41 (h : ℝ) (j : Fin (24+24)) : realification h 41 j = if j = 16 then v17_16_im h else if j = 27 then v17_3_re h else if j = 37 then v17_13_re h else if j = 41 then v17_17_re h else if j = 42 then v17_18_re h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 17 b).im) (fun b : Fin 24 => (residual h 17 b).re) j = _
  fin_cases j <;> norm_num [residual_r17, Fin.addCases, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem real_r18 (h : ℝ) (j : Fin (24+24)) : realification h 18 j = if j = 13 then v18_13_re h else if j = 17 then v18_17_re h else if j = 18 then v18_18_re h else if j = 33 then -v18_9_im h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 18 b).re) (fun b : Fin 24 => -(residual h 18 b).im) j = _
  fin_cases j <;> norm_num [residual_r18, Fin.addCases, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem real_r42 (h : ℝ) (j : Fin (24+24)) : realification h 42 j = if j = 9 then v18_9_im h else if j = 37 then v18_13_re h else if j = 41 then v18_17_re h else if j = 42 then v18_18_re h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 18 b).im) (fun b : Fin 24 => (residual h 18 b).re) j = _
  fin_cases j <;> norm_num [residual_r18, Fin.addCases, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem q_list17 : ∀ j : Fin (24+24), B557.pget B016.Q016 17 j.val = if j = 3 then [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] else if j = 13 then [288, 0, -1152, 0, 1152, 0, 1152, 0, -2880, 0, 1152, 0, 1152, 0, -1152, 0, 288] else if j = 17 then [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] else if j = 18 then [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] else if j = 24 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 33 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 38 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 40 then [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] else [] := by
  intro j
  fin_cases j <;> rfl

theorem pev_l0 (z : ℝ) : B557.pev [] z = 0 := by
  norm_num [B557.pev] <;> ring

theorem pev_l1 (z : ℝ) : B557.pev [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] z = ((6144 * (z ^ 3)) + ((-6144) * (z ^ 5)) + ((-12288) * (z ^ 7)) + (12288 * (z ^ 9)) + (6144 * (z ^ 11)) + ((-6144) * (z ^ 13))) := by
  norm_num [B557.pev] <;> ring

theorem pev_l2 (z : ℝ) : B557.pev [288, 0, -1152, 0, 1152, 0, 1152, 0, -2880, 0, 1152, 0, 1152, 0, -1152, 0, 288] z = (288 + ((-1152) * (z ^ 2)) + (1152 * (z ^ 4)) + (1152 * (z ^ 6)) + ((-2880) * (z ^ 8)) + (1152 * (z ^ 10)) + (1152 * (z ^ 12)) + ((-1152) * (z ^ 14)) + (288 * (z ^ 16))) := by
  norm_num [B557.pev] <;> ring

theorem pev_l3 (z : ℝ) : B557.pev [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] z = (297 + (13047 * (z ^ 2)) + (97810 * (z ^ 4)) + (248697 * (z ^ 6)) + (324778 * (z ^ 8)) + (248697 * (z ^ 10)) + (97810 * (z ^ 12)) + (13047 * (z ^ 14)) + (297 * (z ^ 16))) := by
  norm_num [B557.pev] <;> ring

theorem pev_l4 (z : ℝ) : B557.pev [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] z = (288 + (3456 * (z ^ 2)) + ((-8064) * (z ^ 4)) + ((-3456) * (z ^ 6)) + (15552 * (z ^ 8)) + ((-3456) * (z ^ 10)) + ((-8064) * (z ^ 12)) + (3456 * (z ^ 14)) + (288 * (z ^ 16))) := by
  norm_num [B557.pev] <;> ring

theorem pev_l5 (z : ℝ) : B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0 := by
  norm_num [B557.pev] <;> ring

theorem pev_l6 (z : ℝ) : B557.pev [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] z = (((-4896) * (z ^ 2)) + (6720 * (z ^ 4)) + (127776 * (z ^ 6)) + (232320 * (z ^ 8)) + (127776 * (z ^ 10)) + (6720 * (z ^ 12)) + ((-4896) * (z ^ 14))) := by
  norm_num [B557.pev] <;> ring

noncomputable def q17_3 (z : ℝ) : ℝ := ((6144 * (z ^ 3)) + ((-6144) * (z ^ 5)) + ((-12288) * (z ^ 7)) + (12288 * (z ^ 9)) + (6144 * (z ^ 11)) + ((-6144) * (z ^ 13)))

noncomputable def q17_13 (z : ℝ) : ℝ := (288 + ((-1152) * (z ^ 2)) + (1152 * (z ^ 4)) + (1152 * (z ^ 6)) + ((-2880) * (z ^ 8)) + (1152 * (z ^ 10)) + (1152 * (z ^ 12)) + ((-1152) * (z ^ 14)) + (288 * (z ^ 16)))

noncomputable def q17_17 (z : ℝ) : ℝ := (297 + (13047 * (z ^ 2)) + (97810 * (z ^ 4)) + (248697 * (z ^ 6)) + (324778 * (z ^ 8)) + (248697 * (z ^ 10)) + (97810 * (z ^ 12)) + (13047 * (z ^ 14)) + (297 * (z ^ 16)))

noncomputable def q17_18 (z : ℝ) : ℝ := (288 + (3456 * (z ^ 2)) + ((-8064) * (z ^ 4)) + ((-3456) * (z ^ 6)) + (15552 * (z ^ 8)) + ((-3456) * (z ^ 10)) + ((-8064) * (z ^ 12)) + (3456 * (z ^ 14)) + (288 * (z ^ 16)))

noncomputable def q17_40 (z : ℝ) : ℝ := (((-4896) * (z ^ 2)) + (6720 * (z ^ 4)) + (127776 * (z ^ 6)) + (232320 * (z ^ 8)) + (127776 * (z ^ 10)) + (6720 * (z ^ 12)) + ((-4896) * (z ^ 14)))

theorem q_entry_17_3 (z : ℝ) : B557.pev (B557.pget B016.Q016 17 3) z = q17_3 z := by
  have hp : B557.pget B016.Q016 17 3 = [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] := rfl
  rw [hp]
  exact pev_l1 z

theorem q_entry_17_13 (z : ℝ) : B557.pev (B557.pget B016.Q016 17 13) z = q17_13 z := by
  have hp : B557.pget B016.Q016 17 13 = [288, 0, -1152, 0, 1152, 0, 1152, 0, -2880, 0, 1152, 0, 1152, 0, -1152, 0, 288] := rfl
  rw [hp]
  exact pev_l2 z

theorem q_entry_17_17 (z : ℝ) : B557.pev (B557.pget B016.Q016 17 17) z = q17_17 z := by
  have hp : B557.pget B016.Q016 17 17 = [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] := rfl
  rw [hp]
  exact pev_l3 z

theorem q_entry_17_18 (z : ℝ) : B557.pev (B557.pget B016.Q016 17 18) z = q17_18 z := by
  have hp : B557.pget B016.Q016 17 18 = [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] := rfl
  rw [hp]
  exact pev_l4 z

theorem q_entry_17_40 (z : ℝ) : B557.pev (B557.pget B016.Q016 17 40) z = q17_40 z := by
  have hp : B557.pget B016.Q016 17 40 = [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] := rfl
  rw [hp]
  exact pev_l6 z

theorem q_exterior_17 (z : ℝ) (j : Fin (24+24)) (e3 : j ≠ 3) (e13 : j ≠ 13) (e17 : j ≠ 17) (e18 : j ≠ 18) (e40 : j ≠ 40) : B557.pev (B557.pget B016.Q016 17 j.val) z = 0 := by
  rw [q_list17]
  simp only [e3, e13, e17, e18, e40, if_false, apply_ite (fun p : List Int => B557.pev p z), pev_l0, pev_l5, ite_self]

theorem q_row17 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 17 j.val) z = if j = 3 then q17_3 z else if j = 13 then q17_13 z else if j = 17 then q17_17 z else if j = 18 then q17_18 z else if j = 40 then q17_40 z else 0 := by

  by_cases e3 : j = 3
  · subst j
    change B557.pev (B557.pget B016.Q016 17 3) z = _
    rw [q_entry_17_3]
    simp +decide only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, if_true, if_false]

  by_cases e13 : j = 13
  · subst j
    change B557.pev (B557.pget B016.Q016 17 13) z = _
    rw [q_entry_17_13]
    simp +decide only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, if_true, if_false]

  by_cases e17 : j = 17
  · subst j
    change B557.pev (B557.pget B016.Q016 17 17) z = _
    rw [q_entry_17_17]
    simp +decide only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, if_true, if_false]

  by_cases e18 : j = 18
  · subst j
    change B557.pev (B557.pget B016.Q016 17 18) z = _
    rw [q_entry_17_18]
    simp +decide only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, if_true, if_false]

  by_cases e40 : j = 40
  · subst j
    change B557.pev (B557.pget B016.Q016 17 40) z = _
    rw [q_entry_17_40]
    simp +decide only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, if_true, if_false]

  rw [q_exterior_17 z j e3 e13 e17 e18 e40]
  simp only [e3, e13, e17, e18, e40, if_false]

theorem q_list41 : ∀ j : Fin (24+24), B557.pget B016.Q016 41 j.val = if j = 0 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 9 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 14 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 16 then [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] else if j = 27 then [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] else if j = 37 then [288, 0, -1152, 0, 1152, 0, 1152, 0, -2880, 0, 1152, 0, 1152, 0, -1152, 0, 288] else if j = 41 then [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] else if j = 42 then [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] else [] := by
  intro j
  fin_cases j <;> rfl

theorem pev_l7 (z : ℝ) : B557.pev [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] z = ((4896 * (z ^ 2)) + ((-6720) * (z ^ 4)) + ((-127776) * (z ^ 6)) + ((-232320) * (z ^ 8)) + ((-127776) * (z ^ 10)) + ((-6720) * (z ^ 12)) + (4896 * (z ^ 14))) := by
  norm_num [B557.pev] <;> ring

noncomputable def q41_16 (z : ℝ) : ℝ := ((4896 * (z ^ 2)) + ((-6720) * (z ^ 4)) + ((-127776) * (z ^ 6)) + ((-232320) * (z ^ 8)) + ((-127776) * (z ^ 10)) + ((-6720) * (z ^ 12)) + (4896 * (z ^ 14)))

noncomputable def q41_27 (z : ℝ) : ℝ := ((6144 * (z ^ 3)) + ((-6144) * (z ^ 5)) + ((-12288) * (z ^ 7)) + (12288 * (z ^ 9)) + (6144 * (z ^ 11)) + ((-6144) * (z ^ 13)))

noncomputable def q41_37 (z : ℝ) : ℝ := (288 + ((-1152) * (z ^ 2)) + (1152 * (z ^ 4)) + (1152 * (z ^ 6)) + ((-2880) * (z ^ 8)) + (1152 * (z ^ 10)) + (1152 * (z ^ 12)) + ((-1152) * (z ^ 14)) + (288 * (z ^ 16)))

noncomputable def q41_41 (z : ℝ) : ℝ := (297 + (13047 * (z ^ 2)) + (97810 * (z ^ 4)) + (248697 * (z ^ 6)) + (324778 * (z ^ 8)) + (248697 * (z ^ 10)) + (97810 * (z ^ 12)) + (13047 * (z ^ 14)) + (297 * (z ^ 16)))

noncomputable def q41_42 (z : ℝ) : ℝ := (288 + (3456 * (z ^ 2)) + ((-8064) * (z ^ 4)) + ((-3456) * (z ^ 6)) + (15552 * (z ^ 8)) + ((-3456) * (z ^ 10)) + ((-8064) * (z ^ 12)) + (3456 * (z ^ 14)) + (288 * (z ^ 16)))

theorem q_entry_41_16 (z : ℝ) : B557.pev (B557.pget B016.Q016 41 16) z = q41_16 z := by
  have hp : B557.pget B016.Q016 41 16 = [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] := rfl
  rw [hp]
  exact pev_l7 z

theorem q_entry_41_27 (z : ℝ) : B557.pev (B557.pget B016.Q016 41 27) z = q41_27 z := by
  have hp : B557.pget B016.Q016 41 27 = [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] := rfl
  rw [hp]
  exact pev_l1 z

theorem q_entry_41_37 (z : ℝ) : B557.pev (B557.pget B016.Q016 41 37) z = q41_37 z := by
  have hp : B557.pget B016.Q016 41 37 = [288, 0, -1152, 0, 1152, 0, 1152, 0, -2880, 0, 1152, 0, 1152, 0, -1152, 0, 288] := rfl
  rw [hp]
  exact pev_l2 z

theorem q_entry_41_41 (z : ℝ) : B557.pev (B557.pget B016.Q016 41 41) z = q41_41 z := by
  have hp : B557.pget B016.Q016 41 41 = [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] := rfl
  rw [hp]
  exact pev_l3 z

theorem q_entry_41_42 (z : ℝ) : B557.pev (B557.pget B016.Q016 41 42) z = q41_42 z := by
  have hp : B557.pget B016.Q016 41 42 = [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] := rfl
  rw [hp]
  exact pev_l4 z

theorem q_exterior_41 (z : ℝ) (j : Fin (24+24)) (e16 : j ≠ 16) (e27 : j ≠ 27) (e37 : j ≠ 37) (e41 : j ≠ 41) (e42 : j ≠ 42) : B557.pev (B557.pget B016.Q016 41 j.val) z = 0 := by
  rw [q_list41]
  simp only [e16, e27, e37, e41, e42, if_false, apply_ite (fun p : List Int => B557.pev p z), pev_l0, pev_l5, ite_self]

theorem q_row41 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 41 j.val) z = if j = 16 then q41_16 z else if j = 27 then q41_27 z else if j = 37 then q41_37 z else if j = 41 then q41_41 z else if j = 42 then q41_42 z else 0 := by

  by_cases e16 : j = 16
  · subst j
    change B557.pev (B557.pget B016.Q016 41 16) z = _
    rw [q_entry_41_16]
    simp +decide only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, if_true, if_false]

  by_cases e27 : j = 27
  · subst j
    change B557.pev (B557.pget B016.Q016 41 27) z = _
    rw [q_entry_41_27]
    simp +decide only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, if_true, if_false]

  by_cases e37 : j = 37
  · subst j
    change B557.pev (B557.pget B016.Q016 41 37) z = _
    rw [q_entry_41_37]
    simp +decide only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, if_true, if_false]

  by_cases e41 : j = 41
  · subst j
    change B557.pev (B557.pget B016.Q016 41 41) z = _
    rw [q_entry_41_41]
    simp +decide only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, if_true, if_false]

  by_cases e42 : j = 42
  · subst j
    change B557.pev (B557.pget B016.Q016 41 42) z = _
    rw [q_entry_41_42]
    simp +decide only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, if_true, if_false]

  rw [q_exterior_41 z j e16 e27 e37 e41 e42]
  simp only [e16, e27, e37, e41, e42, if_false]

theorem q_list18 : ∀ j : Fin (24+24), B557.pget B016.Q016 18 j.val = if j = 3 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 13 then [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] else if j = 17 then [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] else if j = 18 then [297, 0, 8439, 0, 82450, 0, 253305, 0, 355498, 0, 253305, 0, 82450, 0, 8439, 0, 297] else if j = 24 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 33 then [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] else if j = 38 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 40 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else [] := by
  intro j
  fin_cases j <;> rfl

theorem pev_l8 (z : ℝ) : B557.pev [297, 0, 8439, 0, 82450, 0, 253305, 0, 355498, 0, 253305, 0, 82450, 0, 8439, 0, 297] z = (297 + (8439 * (z ^ 2)) + (82450 * (z ^ 4)) + (253305 * (z ^ 6)) + (355498 * (z ^ 8)) + (253305 * (z ^ 10)) + (82450 * (z ^ 12)) + (8439 * (z ^ 14)) + (297 * (z ^ 16))) := by
  norm_num [B557.pev] <;> ring

theorem pev_l9 (z : ℝ) : B557.pev [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] z = ((4320 * (z ^ 2)) + (37440 * (z ^ 4)) + (118560 * (z ^ 6)) + (170880 * (z ^ 8)) + (118560 * (z ^ 10)) + (37440 * (z ^ 12)) + (4320 * (z ^ 14))) := by
  norm_num [B557.pev] <;> ring

noncomputable def q18_13 (z : ℝ) : ℝ := (288 + (3456 * (z ^ 2)) + ((-8064) * (z ^ 4)) + ((-3456) * (z ^ 6)) + (15552 * (z ^ 8)) + ((-3456) * (z ^ 10)) + ((-8064) * (z ^ 12)) + (3456 * (z ^ 14)) + (288 * (z ^ 16)))

noncomputable def q18_17 (z : ℝ) : ℝ := (288 + (3456 * (z ^ 2)) + ((-8064) * (z ^ 4)) + ((-3456) * (z ^ 6)) + (15552 * (z ^ 8)) + ((-3456) * (z ^ 10)) + ((-8064) * (z ^ 12)) + (3456 * (z ^ 14)) + (288 * (z ^ 16)))

noncomputable def q18_18 (z : ℝ) : ℝ := (297 + (8439 * (z ^ 2)) + (82450 * (z ^ 4)) + (253305 * (z ^ 6)) + (355498 * (z ^ 8)) + (253305 * (z ^ 10)) + (82450 * (z ^ 12)) + (8439 * (z ^ 14)) + (297 * (z ^ 16)))

noncomputable def q18_33 (z : ℝ) : ℝ := ((4320 * (z ^ 2)) + (37440 * (z ^ 4)) + (118560 * (z ^ 6)) + (170880 * (z ^ 8)) + (118560 * (z ^ 10)) + (37440 * (z ^ 12)) + (4320 * (z ^ 14)))

theorem q_entry_18_13 (z : ℝ) : B557.pev (B557.pget B016.Q016 18 13) z = q18_13 z := by
  have hp : B557.pget B016.Q016 18 13 = [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] := rfl
  rw [hp]
  exact pev_l4 z

theorem q_entry_18_17 (z : ℝ) : B557.pev (B557.pget B016.Q016 18 17) z = q18_17 z := by
  have hp : B557.pget B016.Q016 18 17 = [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] := rfl
  rw [hp]
  exact pev_l4 z

theorem q_entry_18_18 (z : ℝ) : B557.pev (B557.pget B016.Q016 18 18) z = q18_18 z := by
  have hp : B557.pget B016.Q016 18 18 = [297, 0, 8439, 0, 82450, 0, 253305, 0, 355498, 0, 253305, 0, 82450, 0, 8439, 0, 297] := rfl
  rw [hp]
  exact pev_l8 z

theorem q_entry_18_33 (z : ℝ) : B557.pev (B557.pget B016.Q016 18 33) z = q18_33 z := by
  have hp : B557.pget B016.Q016 18 33 = [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] := rfl
  rw [hp]
  exact pev_l9 z

theorem q_exterior_18 (z : ℝ) (j : Fin (24+24)) (e13 : j ≠ 13) (e17 : j ≠ 17) (e18 : j ≠ 18) (e33 : j ≠ 33) : B557.pev (B557.pget B016.Q016 18 j.val) z = 0 := by
  rw [q_list18]
  simp only [e13, e17, e18, e33, if_false, apply_ite (fun p : List Int => B557.pev p z), pev_l0, pev_l5, ite_self]

theorem q_row18 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 18 j.val) z = if j = 13 then q18_13 z else if j = 17 then q18_17 z else if j = 18 then q18_18 z else if j = 33 then q18_33 z else 0 := by

  by_cases e13 : j = 13
  · subst j
    change B557.pev (B557.pget B016.Q016 18 13) z = _
    rw [q_entry_18_13]
    simp +decide only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, if_true, if_false]

  by_cases e17 : j = 17
  · subst j
    change B557.pev (B557.pget B016.Q016 18 17) z = _
    rw [q_entry_18_17]
    simp +decide only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, if_true, if_false]

  by_cases e18 : j = 18
  · subst j
    change B557.pev (B557.pget B016.Q016 18 18) z = _
    rw [q_entry_18_18]
    simp +decide only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, if_true, if_false]

  by_cases e33 : j = 33
  · subst j
    change B557.pev (B557.pget B016.Q016 18 33) z = _
    rw [q_entry_18_33]
    simp +decide only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, if_true, if_false]

  rw [q_exterior_18 z j e13 e17 e18 e33]
  simp only [e13, e17, e18, e33, if_false]

theorem q_list42 : ∀ j : Fin (24+24), B557.pget B016.Q016 42 j.val = if j = 0 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 9 then [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] else if j = 14 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 16 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 27 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 37 then [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] else if j = 41 then [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] else if j = 42 then [297, 0, 8439, 0, 82450, 0, 253305, 0, 355498, 0, 253305, 0, 82450, 0, 8439, 0, 297] else [] := by
  intro j
  fin_cases j <;> rfl

theorem pev_l10 (z : ℝ) : B557.pev [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] z = (((-4320) * (z ^ 2)) + ((-37440) * (z ^ 4)) + ((-118560) * (z ^ 6)) + ((-170880) * (z ^ 8)) + ((-118560) * (z ^ 10)) + ((-37440) * (z ^ 12)) + ((-4320) * (z ^ 14))) := by
  norm_num [B557.pev] <;> ring

noncomputable def q42_9 (z : ℝ) : ℝ := (((-4320) * (z ^ 2)) + ((-37440) * (z ^ 4)) + ((-118560) * (z ^ 6)) + ((-170880) * (z ^ 8)) + ((-118560) * (z ^ 10)) + ((-37440) * (z ^ 12)) + ((-4320) * (z ^ 14)))

noncomputable def q42_37 (z : ℝ) : ℝ := (288 + (3456 * (z ^ 2)) + ((-8064) * (z ^ 4)) + ((-3456) * (z ^ 6)) + (15552 * (z ^ 8)) + ((-3456) * (z ^ 10)) + ((-8064) * (z ^ 12)) + (3456 * (z ^ 14)) + (288 * (z ^ 16)))

noncomputable def q42_41 (z : ℝ) : ℝ := (288 + (3456 * (z ^ 2)) + ((-8064) * (z ^ 4)) + ((-3456) * (z ^ 6)) + (15552 * (z ^ 8)) + ((-3456) * (z ^ 10)) + ((-8064) * (z ^ 12)) + (3456 * (z ^ 14)) + (288 * (z ^ 16)))

noncomputable def q42_42 (z : ℝ) : ℝ := (297 + (8439 * (z ^ 2)) + (82450 * (z ^ 4)) + (253305 * (z ^ 6)) + (355498 * (z ^ 8)) + (253305 * (z ^ 10)) + (82450 * (z ^ 12)) + (8439 * (z ^ 14)) + (297 * (z ^ 16)))

theorem q_entry_42_9 (z : ℝ) : B557.pev (B557.pget B016.Q016 42 9) z = q42_9 z := by
  have hp : B557.pget B016.Q016 42 9 = [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] := rfl
  rw [hp]
  exact pev_l10 z

theorem q_entry_42_37 (z : ℝ) : B557.pev (B557.pget B016.Q016 42 37) z = q42_37 z := by
  have hp : B557.pget B016.Q016 42 37 = [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] := rfl
  rw [hp]
  exact pev_l4 z

theorem q_entry_42_41 (z : ℝ) : B557.pev (B557.pget B016.Q016 42 41) z = q42_41 z := by
  have hp : B557.pget B016.Q016 42 41 = [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] := rfl
  rw [hp]
  exact pev_l4 z

theorem q_entry_42_42 (z : ℝ) : B557.pev (B557.pget B016.Q016 42 42) z = q42_42 z := by
  have hp : B557.pget B016.Q016 42 42 = [297, 0, 8439, 0, 82450, 0, 253305, 0, 355498, 0, 253305, 0, 82450, 0, 8439, 0, 297] := rfl
  rw [hp]
  exact pev_l8 z

theorem q_exterior_42 (z : ℝ) (j : Fin (24+24)) (e9 : j ≠ 9) (e37 : j ≠ 37) (e41 : j ≠ 41) (e42 : j ≠ 42) : B557.pev (B557.pget B016.Q016 42 j.val) z = 0 := by
  rw [q_list42]
  simp only [e9, e37, e41, e42, if_false, apply_ite (fun p : List Int => B557.pev p z), pev_l0, pev_l5, ite_self]

theorem q_row42 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 42 j.val) z = if j = 9 then q42_9 z else if j = 37 then q42_37 z else if j = 41 then q42_41 z else if j = 42 then q42_42 z else 0 := by

  by_cases e9 : j = 9
  · subst j
    change B557.pev (B557.pget B016.Q016 42 9) z = _
    rw [q_entry_42_9]
    simp +decide only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, if_true, if_false]

  by_cases e37 : j = 37
  · subst j
    change B557.pev (B557.pget B016.Q016 42 37) z = _
    rw [q_entry_42_37]
    simp +decide only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, if_true, if_false]

  by_cases e41 : j = 41
  · subst j
    change B557.pev (B557.pget B016.Q016 42 41) z = _
    rw [q_entry_42_41]
    simp +decide only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, if_true, if_false]

  by_cases e42 : j = 42
  · subst j
    change B557.pev (B557.pget B016.Q016 42 42) z = _
    rw [q_entry_42_42]
    simp +decide only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, if_true, if_false]

  rw [q_exterior_42 z j e9 e37 e41 e42]
  simp only [e9, e37, e41, e42, if_false]

noncomputable def scale (z : ℝ) : ℝ := 64 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2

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

theorem clear_17_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (v17_3_re (2 * z / (1 + z ^ 2))) = q17_3 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [v17_3_re, a, hp, hs, hq, scale, q17_3]
  field_simp
  ring

theorem clear_17_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (v17_13_re (2 * z / (1 + z ^ 2))) = q17_13 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [v17_13_re, a, hp, hs, hq, scale, q17_13]
  field_simp
  ring

theorem clear_17_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (-v17_16_im (2 * z / (1 + z ^ 2))) = q17_40 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [v17_16_im, a, hp, hs, hq, scale, q17_40]
  field_simp
  ring

theorem clear_17_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (v17_17_re (2 * z / (1 + z ^ 2))) = q17_17 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [v17_17_re, a, hp, hs, hq, scale, q17_17]
  field_simp
  ring

theorem clear_17_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (v17_18_re (2 * z / (1 + z ^ 2))) = q17_18 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [v17_18_re, a, hp, hs, hq, scale, q17_18]
  field_simp
  ring

theorem clear_41_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (v17_3_re (2 * z / (1 + z ^ 2))) = q41_27 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [v17_3_re, a, hp, hs, hq, scale, q41_27]
  field_simp
  ring

theorem clear_41_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (v17_13_re (2 * z / (1 + z ^ 2))) = q41_37 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [v17_13_re, a, hp, hs, hq, scale, q41_37]
  field_simp
  ring

theorem clear_41_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (v17_16_im (2 * z / (1 + z ^ 2))) = q41_16 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [v17_16_im, a, hp, hs, hq, scale, q41_16]
  field_simp
  ring

theorem clear_41_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (v17_17_re (2 * z / (1 + z ^ 2))) = q41_41 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [v17_17_re, a, hp, hs, hq, scale, q41_41]
  field_simp
  ring

theorem clear_41_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (v17_18_re (2 * z / (1 + z ^ 2))) = q41_42 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [v17_18_re, a, hp, hs, hq, scale, q41_42]
  field_simp
  ring

theorem clear_18_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (-v18_9_im (2 * z / (1 + z ^ 2))) = q18_33 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [v18_9_im, a, hp, hs, hq, scale, q18_33]
  field_simp
  ring

theorem clear_18_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (v18_13_re (2 * z / (1 + z ^ 2))) = q18_13 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [v18_13_re, a, hp, hs, hq, scale, q18_13]
  field_simp
  ring

theorem clear_18_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (v18_17_re (2 * z / (1 + z ^ 2))) = q18_17 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [v18_17_re, a, hp, hs, hq, scale, q18_17]
  field_simp
  ring

theorem clear_18_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (v18_18_re (2 * z / (1 + z ^ 2))) = q18_18 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [v18_18_re, a, hp, hs, hq, scale, q18_18]
  field_simp
  ring

theorem clear_42_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (v18_9_im (2 * z / (1 + z ^ 2))) = q42_9 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [v18_9_im, a, hp, hs, hq, scale, q42_9]
  field_simp
  ring

theorem clear_42_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (v18_13_re (2 * z / (1 + z ^ 2))) = q42_37 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [v18_13_re, a, hp, hs, hq, scale, q42_37]
  field_simp
  ring

theorem clear_42_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (v18_17_re (2 * z / (1 + z ^ 2))) = q42_41 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [v18_17_re, a, hp, hs, hq, scale, q42_41]
  field_simp
  ring

theorem clear_42_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (v18_18_re (2 * z / (1 + z ^ 2))) = q42_42 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  simp only [v18_18_re, a, hp, hs, hq, scale, q42_42]
  field_simp
  ring

theorem rows_reduced_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin (24+24))
    (hi : i.val = 17 ∨ i.val = 41) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z = scale z * realification (2 * z / (1 + z ^ 2)) i j := by
  rcases hi with hi | hi

  · have he : i = (17 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 17 j.val) z = _
    rw [q_row17, real_r17]
    simp only [mul_ite, mul_zero, clear_17_3 z hz0 hz1, clear_17_13 z hz0 hz1, clear_17_40 z hz0 hz1, clear_17_17 z hz0 hz1, clear_17_18 z hz0 hz1]

  · have he : i = (41 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 41 j.val) z = _
    rw [q_row41, real_r41]
    simp only [mul_ite, mul_zero, clear_41_27 z hz0 hz1, clear_41_37 z hz0 hz1, clear_41_16 z hz0 hz1, clear_41_41 z hz0 hz1, clear_41_42 z hz0 hz1]

theorem rows_reduced_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin (24+24))
    (hi : i.val = 18 ∨ i.val = 42) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z = scale z * realification (2 * z / (1 + z ^ 2)) i j := by
  rcases hi with hi | hi

  · have he : i = (18 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 18 j.val) z = _
    rw [q_row18, real_r18]
    simp only [mul_ite, mul_zero, clear_18_33 z hz0 hz1, clear_18_13 z hz0 hz1, clear_18_17 z hz0 hz1, clear_18_18 z hz0 hz1]

  · have he : i = (42 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 42 j.val) z = _
    rw [q_row42, real_r42]
    simp only [mul_ite, mul_zero, clear_42_9 z hz0 hz1, clear_42_37 z hz0 hz1, clear_42_41 z hz0 hz1, clear_42_42 z hz0 hz1]

theorem literal_tail016_row_17
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 17 ∨ i.val = 41) :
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
  have hAr : Ar = realification h := by
    simp only [Ar, realification, hR] <;> rfl
  rw [hAr]
  exact rows_reduced_17 z hz0 hz1 i j hi

theorem literal_tail016_row_18
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 18 ∨ i.val = 42) :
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
  have hAr : Ar = realification h := by
    simp only [Ar, realification, hR] <;> rfl
  rw [hAr]
  exact rows_reduced_18 z hz0 hz1 i j hi

end CPhysTail016Rows17_18Clearing240
