import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import K016Cert
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysTail016Rows22_23Clearing240
open CPhysOutputHermitianSymmetries134 (lift)

/-! Paired rows 22, 46 and 23, 47 of the realified literal residual against B016.Q016.
Rows 46 = natAdd 24 22 and 47 = natAdd 24 23 read the complex rows R4 22 and R4 23.
Slot 7 couples to slot 2 through `j`, so the Gram block is {7, 8, 22, 23}. -/

noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT

theorem mul_row {A B : Mat24} {i : Fin 24} {f : Fin 24 → ℝ}
    (hA : ∀ k, A i k = f k) (j : Fin 24) : (A * B) i j = ∑ k, f k * B k j := by
  rw [Matrix.mul_apply]
  simp only [hA]

theorem tx_r22 : ∀ j : Fin 24, Tx 22 j = (if j = 3 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r22 : ∀ j : Fin 24, Tt 22 j = (if j = 8 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r22 : ∀ j : Fin 24, (Tx + Tt) 22 j = (if j = 3 then (-1 : ℝ) else 0) + (if j = 8 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r22, tt_r22]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem tx_r3 : ∀ j : Fin 24, Tx 3 j = (if j = 8 then (1 : ℝ) else 0) + (if j = 22 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r3 : ∀ j : Fin 24, Tt 3 j = 0 := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r3 : ∀ j : Fin 24, (Tx + Tt) 3 j = (if j = 8 then (1 : ℝ) else 0) + (if j = 22 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r3, tt_r3]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem tx_r8 : ∀ j : Fin 24, Tx 8 j = (if j = 3 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r8 : ∀ j : Fin 24, Tt 8 j = (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r8 : ∀ j : Fin 24, (Tx + Tt) 8 j = (if j = 3 then (1 : ℝ) else 0) + (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r8, tt_r8]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_t_t_r22 : ∀ j : Fin 24, ((Tx + Tt) * (Tx + Tt)) 22 j = (if j = 3 then (1 : ℝ) else 0) + (if j = 8 then (-1 : ℝ) else 0) + (if j = 22 then (2 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r3, t_r8]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_t_tt_r22 : ∀ j : Fin 24, ((Tx + Tt) * Tt) 22 j = (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r3, tt_r8]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_tt_t_r22 : ∀ j : Fin 24, (Tt * (Tx + Tt)) 22 j = (if j = 3 then (1 : ℝ) else 0) + (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r8]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem y_r22 : ∀ j : Fin 24, Y 22 j = (if j = 16 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r16 : ∀ j : Fin 24, L 16 j = (if j = 17 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_l_r22 : ∀ j : Fin 24, (Y * L) 22 j = (if j = 17 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r16]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem x_r22 : ∀ j : Fin 24, X 22 j = (if j = 13 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r13 : ∀ j : Fin 24, Tx 13 j = (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tx_r22 : ∀ j : Fin 24, (X * Tx) 22 j = (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r13]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem tt_r13 : ∀ j : Fin 24, Tt 13 j = (if j = 17 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tt_r22 : ∀ j : Fin 24, (X * Tt) 22 j = (if j = 17 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r13]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem tx_r17 : ∀ j : Fin 24, Tx 17 j = (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_l_tx_r16 : ∀ j : Fin 24, (L * Tx) 16 j = (if j = 18 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row l_r16]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r17]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem tx_r16 : ∀ j : Fin 24, Tx 16 j = (if j = 9 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r9 : ∀ j : Fin 24, L 9 j = 0 := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tx_l_r16 : ∀ j : Fin 24, (Tx * L) 16 j = 0 := by
  intro j
  rw [mul_row tx_r16]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r9]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem sub_mul_l_tx_mul_tx_l_r16 : ∀ j : Fin 24, (L * Tx - Tx * L) 16 j = (if j = 18 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.sub_apply, mul_l_tx_r16, mul_tx_l_r16]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_y_sub_mul_l_tx_mul_tx_l_r22 : ∀ j : Fin 24, (Y * (L * Tx - Tx * L)) 22 j = (if j = 18 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, sub_mul_l_tx_mul_tx_l_r16]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem y_r13 : ∀ j : Fin 24, Y 13 j = (if j = 7 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_y_r22 : ∀ j : Fin 24, (X * Y) 22 j = (if j = 7 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, y_r13]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem l_r7 : ∀ j : Fin 24, L 7 j = (if j = 8 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_mul_x_y_l_r22 : ∀ j : Fin 24, (X * Y * L) 22 j = (if j = 8 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row mul_x_y_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r7]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_tt_tt_r22 : ∀ j : Fin 24, (Tt * Tt) 22 j = (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r22]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r8]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem tx_r23 : ∀ j : Fin 24, Tx 23 j = (if j = 0 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r23 : ∀ j : Fin 24, Tt 23 j = (if j = 7 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r23 : ∀ j : Fin 24, (Tx + Tt) 23 j = (if j = 0 then (1 : ℝ) else 0) + (if j = 7 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r23, tt_r23]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem tx_r0 : ∀ j : Fin 24, Tx 0 j = (if j = 7 then (1 : ℝ) else 0) + (if j = 23 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r0 : ∀ j : Fin 24, Tt 0 j = 0 := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r0 : ∀ j : Fin 24, (Tx + Tt) 0 j = (if j = 7 then (1 : ℝ) else 0) + (if j = 23 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r0, tt_r0]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem tx_r7 : ∀ j : Fin 24, Tx 7 j = (if j = 0 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r7 : ∀ j : Fin 24, Tt 7 j = (if j = 23 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r7 : ∀ j : Fin 24, (Tx + Tt) 7 j = (if j = 0 then (1 : ℝ) else 0) + (if j = 23 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r7, tt_r7]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_t_t_r23 : ∀ j : Fin 24, ((Tx + Tt) * (Tx + Tt)) 23 j = (if j = 0 then (-1 : ℝ) else 0) + (if j = 7 then (1 : ℝ) else 0) + (if j = 23 then (2 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r0, t_r7]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_t_tt_r23 : ∀ j : Fin 24, ((Tx + Tt) * Tt) 23 j = (if j = 23 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r0, tt_r7]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_tt_t_r23 : ∀ j : Fin 24, (Tt * (Tx + Tt)) 23 j = (if j = 0 then (-1 : ℝ) else 0) + (if j = 23 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r7]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem y_r23 : ∀ j : Fin 24, Y 23 j = (if j = 17 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r17 : ∀ j : Fin 24, L 17 j = (if j = 16 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_l_r23 : ∀ j : Fin 24, (Y * L) 23 j = (if j = 16 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r17]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem x_r23 : ∀ j : Fin 24, X 23 j = (if j = 14 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r14 : ∀ j : Fin 24, Tx 14 j = (if j = 9 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tx_r23 : ∀ j : Fin 24, (X * Tx) 23 j = (if j = 9 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r14]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem tt_r14 : ∀ j : Fin 24, Tt 14 j = (if j = 16 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tt_r23 : ∀ j : Fin 24, (X * Tt) 23 j = (if j = 16 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r14]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_l_tx_r17 : ∀ j : Fin 24, (L * Tx) 17 j = (if j = 9 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row l_r17]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r16]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem l_r18 : ∀ j : Fin 24, L 18 j = 0 := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tx_l_r17 : ∀ j : Fin 24, (Tx * L) 17 j = 0 := by
  intro j
  rw [mul_row tx_r17]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r18]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem sub_mul_l_tx_mul_tx_l_r17 : ∀ j : Fin 24, (L * Tx - Tx * L) 17 j = (if j = 9 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.sub_apply, mul_l_tx_r17, mul_tx_l_r17]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_y_sub_mul_l_tx_mul_tx_l_r23 : ∀ j : Fin 24, (Y * (L * Tx - Tx * L)) 23 j = (if j = 9 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, sub_mul_l_tx_mul_tx_l_r17]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem y_r14 : ∀ j : Fin 24, Y 14 j = (if j = 8 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_y_r23 : ∀ j : Fin 24, (X * Y) 23 j = (if j = 8 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, y_r14]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem l_r8 : ∀ j : Fin 24, L 8 j = (if j = 7 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_mul_x_y_l_r23 : ∀ j : Fin 24, (X * Y * L) 23 j = (if j = 7 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row mul_x_y_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r8]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem mul_tt_tt_r23 : ∀ j : Fin 24, (Tt * Tt) 23 j = (if j = 23 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r23]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r7]
  all_goals (fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem l_r22 : ∀ j : Fin 24, L 22 j = (if j = 23 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r23 : ∀ j : Fin 24, L 23 j = (if j = 22 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]


theorem nwf (h r : ℝ) : ZPN209.litN h r =
    r ^ 4 • ((Tx + Tt) + (Tx + Tt) * (Tx + Tt)) +
    (r ^ 2 * h ^ 2) • ((4 : ℝ) • Tx + (4 : ℝ) • ((Tx + Tt) * Tt + Tt * (Tx + Tt))) +
    (r * h ^ 3) • ((-(16 / 3 : ℝ)) • (Y * L) + (8 / 3 : ℝ) • (X * Tx) -
      (16 / 3 : ℝ) • (X * Tt) + (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))) +
    h ^ 4 • ((16 / 3 : ℝ) • Tt - (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)) :=
  CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r

theorem n_r22 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 22 j =
    (if j = 22 then 16*h ^ 4 + 8*h ^ 2*r ^ 2 + 2*r ^ 4 else 0) := by
  rw [nwf]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    tx_r22, tt_r22, t_r22, tx_r3, tt_r3, t_r3, tx_r8, tt_r8, t_r8, mul_t_t_r22, mul_t_tt_r22, mul_tt_t_r22, y_r22, l_r16, mul_y_l_r22, x_r22, tx_r13, mul_x_tx_r22, tt_r13, mul_x_tt_r22, tx_r17, mul_l_tx_r16, tx_r16, l_r9, mul_tx_l_r16, sub_mul_l_tx_mul_tx_l_r16, mul_y_sub_mul_l_tx_mul_tx_l_r22, y_r13, mul_x_y_r22, l_r7, mul_mul_x_y_l_r22, mul_tt_tt_r22]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem n_r23 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 23 j =
    (if j = 23 then 16*h ^ 4 + 8*h ^ 2*r ^ 2 + 2*r ^ 4 else 0) := by
  rw [nwf]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    tx_r22, tt_r22, t_r22, tx_r3, tt_r3, t_r3, tx_r8, tt_r8, t_r8, mul_t_t_r22, mul_t_tt_r22, mul_tt_t_r22, y_r22, l_r16, mul_y_l_r22, x_r22, tx_r13, mul_x_tx_r22, tt_r13, mul_x_tt_r22, tx_r17, mul_l_tx_r16, tx_r16, l_r9, mul_tx_l_r16, sub_mul_l_tx_mul_tx_l_r16, mul_y_sub_mul_l_tx_mul_tx_l_r22, y_r13, mul_x_y_r22, l_r7, mul_mul_x_y_l_r22, mul_tt_tt_r22, tx_r23, tt_r23, t_r23, tx_r0, tt_r0, t_r0, tx_r7, tt_r7, t_r7, mul_t_t_r23, mul_t_tt_r23, mul_tt_t_r23, y_r23, l_r17, mul_y_l_r23, x_r23, tx_r14, mul_x_tx_r23, tt_r14, mul_x_tt_r23, mul_l_tx_r17, l_r18, mul_tx_l_r17, sub_mul_l_tx_mul_tx_l_r17, mul_y_sub_mul_l_tx_mul_tx_l_r23, y_r14, mul_x_y_r23, l_r8, mul_mul_x_y_l_r23, mul_tt_tt_r23]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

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

theorem slot7 : slot (7 : Fin 24) = 2 := Fin.ext rfl

theorem g_r7 : ∀ k : Fin 24, G 7 k = (if k = 8 then (-1 : ℝ) else 0) + (if k = 22 then (1 : ℝ) else 0) := by
  intro k
  change KWCPhys363.j (slot 7) (slot k) * (1 : Mat3) (fibre 7) (fibre k) + L 7 k = _
  rw [slot7, j_row2, l_r7 k]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem slot8 : slot (8 : Fin 24) = 2 := Fin.ext rfl

theorem g_r8 : ∀ k : Fin 24, G 8 k = (if k = 7 then (1 : ℝ) else 0) + (if k = 23 then (1 : ℝ) else 0) := by
  intro k
  change KWCPhys363.j (slot 8) (slot k) * (1 : Mat3) (fibre 8) (fibre k) + L 8 k = _
  rw [slot8, j_row2, l_r8 k]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem slot22 : slot (22 : Fin 24) = 7 := Fin.ext rfl

theorem g_r22 : ∀ k : Fin 24, G 22 k = (if k = 7 then (-1 : ℝ) else 0) + (if k = 23 then (-1 : ℝ) else 0) := by
  intro k
  change KWCPhys363.j (slot 22) (slot k) * (1 : Mat3) (fibre 22) (fibre k) + L 22 k = _
  rw [slot22, j_row7, l_r22 k]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem slot23 : slot (23 : Fin 24) = 7 := Fin.ext rfl

theorem g_r23 : ∀ k : Fin 24, G 23 k = (if k = 8 then (-1 : ℝ) else 0) + (if k = 22 then (1 : ℝ) else 0) := by
  intro k
  change KWCPhys363.j (slot 23) (slot k) * (1 : Mat3) (fibre 23) (fibre k) + L 23 k = _
  rw [slot23, j_row7, l_r23 k]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem g_c22 (k : Fin 24) : G k 22 = -G 22 k := by
  have hs := congrArg (fun A : Mat24 => A 22 k) KWCPhysFrame007.G_skew
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hs
  rw [hs]

theorem l_c22 : ∀ j : Fin 24, L j 22 = (if j = 23 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem g_c23 (k : Fin 24) : G k 23 = -G 23 k := by
  have hs := congrArg (fun A : Mat24 => A 23 k) KWCPhysFrame007.G_skew
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hs
  rw [hs]

theorem l_c23 : ∀ j : Fin 24, L j 23 = (if j = 22 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

noncomputable def mode (b : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  ((4 : ℂ) * Complex.I) • 1 + lift (G + b • L)

theorem mode_r7 (b : ℝ) (j : Fin 24) : mode b 7 j = (if j = 7 then 4 * Complex.I else 0) + (if j = 8 then ((-(1 + b) : ℝ) : ℂ) else 0) + (if j = 22 then ((1 : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r7, l_r7]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_r8 (b : ℝ) (j : Fin 24) : mode b 8 j = (if j = 7 then ((1 + b : ℝ) : ℂ) else 0) + (if j = 8 then 4 * Complex.I else 0) + (if j = 23 then ((1 : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r8, l_r8]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_r22 (b : ℝ) (j : Fin 24) : mode b 22 j = (if j = 7 then ((-1 : ℝ) : ℂ) else 0) + (if j = 22 then 4 * Complex.I else 0) + (if j = 23 then ((-(1 + b) : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r22, l_r22]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_r23 (b : ℝ) (j : Fin 24) : mode b 23 j = (if j = 8 then ((-1 : ℝ) : ℂ) else 0) + (if j = 22 then ((1 + b : ℝ) : ℂ) else 0) + (if j = 23 then 4 * Complex.I else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_r23, l_r23]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_c22 (b : ℝ) (k : Fin 24) : mode b k 22 = (if k = 7 then ((1 : ℝ) : ℂ) else 0) + (if k = 22 then 4 * Complex.I else 0) + (if k = 23 then ((1 + b : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_c22, g_r22, l_c22]
  fin_cases k <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_r22 (b : ℝ) (j : Fin 24) :
    ((mode b).conjTranspose * mode b) 22 j = (if j = 7 then 8 * Complex.I else 0) + (if j = 8 then ((-(2 * (1 + b)) : ℝ) : ℂ) else 0) + (if j = 22 then ((17 + (1 + b) ^ 2 : ℝ) : ℂ) else 0) + (if j = 23 then ((8 * (1 + b) : ℝ) : ℂ) * Complex.I else 0) := by
  have hs : ((mode b).conjTranspose * mode b) 22 j =
      star (((1 : ℝ) : ℂ)) * mode b 7 j + star (4 * Complex.I) * mode b 22 j + star (((1 + b : ℝ) : ℂ)) * mode b 23 j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_c22, star_add,
      apply_ite (star : ℂ → ℂ), star_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hs, mode_r7, mode_r22, mode_r23]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, sq] <;> ring

theorem mode_c23 (b : ℝ) (k : Fin 24) : mode b k 23 = (if k = 8 then ((1 : ℝ) : ℂ) else 0) + (if k = 22 then ((-(1 + b) : ℝ) : ℂ) else 0) + (if k = 23 then 4 * Complex.I else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_c23, g_r23, l_c23]
  fin_cases k <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_r23 (b : ℝ) (j : Fin 24) :
    ((mode b).conjTranspose * mode b) 23 j = (if j = 7 then ((2 * (1 + b) : ℝ) : ℂ) else 0) + (if j = 8 then 8 * Complex.I else 0) + (if j = 22 then ((-(8 * (1 + b)) : ℝ) : ℂ) * Complex.I else 0) + (if j = 23 then ((17 + (1 + b) ^ 2 : ℝ) : ℂ) else 0) := by
  have hs : ((mode b).conjTranspose * mode b) 23 j =
      star (((1 : ℝ) : ℂ)) * mode b 8 j + star (((-(1 + b) : ℝ) : ℂ)) * mode b 22 j + star (4 * Complex.I) * mode b 23 j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_c23, star_add,
      apply_ite (star : ℂ → ℂ), star_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hs, mode_r8, mode_r22, mode_r23]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, sq] <;> ring

/-! ## The literal residual and its rows 22, 23. -/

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
noncomputable def ei (h : ℝ) : ℝ := (p h)⁻¹ * (8 * (1 + a h) - 1 / 2)
noncomputable def e7 (h : ℝ) : ℝ := (p h)⁻¹ * (8 - 1 / 2)
noncomputable def c8 (h : ℝ) : ℝ := (p h)⁻¹ * (-(2 * (1 + a h)) + 2 / 16)

theorem residual_r22 (h : ℝ) (j : Fin 24) : residual h 22 j = (if j = 7 then (((e7 h : ℝ)) : ℂ) * Complex.I else 0) + (if j = 8 then (((c8 h : ℝ)) : ℂ) else 0) + (if j = 22 then (((dg h : ℝ)) : ℂ) else 0) + (if j = 23 then (((ei h : ℝ)) : ℂ) * Complex.I else 0) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_r22, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r22, Matrix.one_apply]
  by_cases hj7 : j = 7
  · subst hj7
    simp only [if_true, if_neg (show ¬ (((7 : Fin 24)) = 8) by decide), if_neg (show ¬ (((7 : Fin 24)) = 22) by decide), if_neg (show ¬ (((7 : Fin 24)) = 23) by decide), if_neg (show ¬ (((8 : Fin 24)) = 7) by decide), if_neg (show ¬ (((8 : Fin 24)) = 22) by decide), if_neg (show ¬ (((8 : Fin 24)) = 23) by decide), if_neg (show ¬ (((22 : Fin 24)) = 7) by decide), if_neg (show ¬ (((22 : Fin 24)) = 8) by decide), if_neg (show ¬ (((22 : Fin 24)) = 23) by decide), if_neg (show ¬ (((23 : Fin 24)) = 7) by decide), if_neg (show ¬ (((23 : Fin 24)) = 8) by decide), if_neg (show ¬ (((23 : Fin 24)) = 22) by decide)]
    simp only [e7]; push_cast; ring
  by_cases hj8 : j = 8
  · subst hj8
    simp only [if_true, if_neg (show ¬ (((7 : Fin 24)) = 8) by decide), if_neg (show ¬ (((7 : Fin 24)) = 22) by decide), if_neg (show ¬ (((7 : Fin 24)) = 23) by decide), if_neg (show ¬ (((8 : Fin 24)) = 7) by decide), if_neg (show ¬ (((8 : Fin 24)) = 22) by decide), if_neg (show ¬ (((8 : Fin 24)) = 23) by decide), if_neg (show ¬ (((22 : Fin 24)) = 7) by decide), if_neg (show ¬ (((22 : Fin 24)) = 8) by decide), if_neg (show ¬ (((22 : Fin 24)) = 23) by decide), if_neg (show ¬ (((23 : Fin 24)) = 7) by decide), if_neg (show ¬ (((23 : Fin 24)) = 8) by decide), if_neg (show ¬ (((23 : Fin 24)) = 22) by decide)]
    simp only [c8]; push_cast; ring
  by_cases hj22 : j = 22
  · subst hj22
    simp only [if_true, if_neg (show ¬ (((7 : Fin 24)) = 8) by decide), if_neg (show ¬ (((7 : Fin 24)) = 22) by decide), if_neg (show ¬ (((7 : Fin 24)) = 23) by decide), if_neg (show ¬ (((8 : Fin 24)) = 7) by decide), if_neg (show ¬ (((8 : Fin 24)) = 22) by decide), if_neg (show ¬ (((8 : Fin 24)) = 23) by decide), if_neg (show ¬ (((22 : Fin 24)) = 7) by decide), if_neg (show ¬ (((22 : Fin 24)) = 8) by decide), if_neg (show ¬ (((22 : Fin 24)) = 23) by decide), if_neg (show ¬ (((23 : Fin 24)) = 7) by decide), if_neg (show ¬ (((23 : Fin 24)) = 8) by decide), if_neg (show ¬ (((23 : Fin 24)) = 22) by decide)]
    simp only [dg]; push_cast; ring
  by_cases hj23 : j = 23
  · subst hj23
    simp only [if_true, if_neg (show ¬ (((7 : Fin 24)) = 8) by decide), if_neg (show ¬ (((7 : Fin 24)) = 22) by decide), if_neg (show ¬ (((7 : Fin 24)) = 23) by decide), if_neg (show ¬ (((8 : Fin 24)) = 7) by decide), if_neg (show ¬ (((8 : Fin 24)) = 22) by decide), if_neg (show ¬ (((8 : Fin 24)) = 23) by decide), if_neg (show ¬ (((22 : Fin 24)) = 7) by decide), if_neg (show ¬ (((22 : Fin 24)) = 8) by decide), if_neg (show ¬ (((22 : Fin 24)) = 23) by decide), if_neg (show ¬ (((23 : Fin 24)) = 7) by decide), if_neg (show ¬ (((23 : Fin 24)) = 8) by decide), if_neg (show ¬ (((23 : Fin 24)) = 22) by decide)]
    simp only [ei]; push_cast; ring
  simp only [hj7, hj8, hj22, hj23, Ne.symm hj22, Ne.symm hj23, if_false]
  push_cast; ring

theorem residual_r23 (h : ℝ) (j : Fin 24) : residual h 23 j = (if j = 7 then (((-c8 h : ℝ)) : ℂ) else 0) + (if j = 8 then (((e7 h : ℝ)) : ℂ) * Complex.I else 0) + (if j = 22 then (((-ei h : ℝ)) : ℂ) * Complex.I else 0) + (if j = 23 then (((dg h : ℝ)) : ℂ) else 0) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_r23, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r23, Matrix.one_apply]
  by_cases hj7 : j = 7
  · subst hj7
    simp only [if_true, if_neg (show ¬ (((7 : Fin 24)) = 8) by decide), if_neg (show ¬ (((7 : Fin 24)) = 22) by decide), if_neg (show ¬ (((7 : Fin 24)) = 23) by decide), if_neg (show ¬ (((8 : Fin 24)) = 7) by decide), if_neg (show ¬ (((8 : Fin 24)) = 22) by decide), if_neg (show ¬ (((8 : Fin 24)) = 23) by decide), if_neg (show ¬ (((22 : Fin 24)) = 7) by decide), if_neg (show ¬ (((22 : Fin 24)) = 8) by decide), if_neg (show ¬ (((22 : Fin 24)) = 23) by decide), if_neg (show ¬ (((23 : Fin 24)) = 7) by decide), if_neg (show ¬ (((23 : Fin 24)) = 8) by decide), if_neg (show ¬ (((23 : Fin 24)) = 22) by decide)]
    simp only [c8]; push_cast; ring
  by_cases hj8 : j = 8
  · subst hj8
    simp only [if_true, if_neg (show ¬ (((7 : Fin 24)) = 8) by decide), if_neg (show ¬ (((7 : Fin 24)) = 22) by decide), if_neg (show ¬ (((7 : Fin 24)) = 23) by decide), if_neg (show ¬ (((8 : Fin 24)) = 7) by decide), if_neg (show ¬ (((8 : Fin 24)) = 22) by decide), if_neg (show ¬ (((8 : Fin 24)) = 23) by decide), if_neg (show ¬ (((22 : Fin 24)) = 7) by decide), if_neg (show ¬ (((22 : Fin 24)) = 8) by decide), if_neg (show ¬ (((22 : Fin 24)) = 23) by decide), if_neg (show ¬ (((23 : Fin 24)) = 7) by decide), if_neg (show ¬ (((23 : Fin 24)) = 8) by decide), if_neg (show ¬ (((23 : Fin 24)) = 22) by decide)]
    simp only [e7]; push_cast; ring
  by_cases hj22 : j = 22
  · subst hj22
    simp only [if_true, if_neg (show ¬ (((7 : Fin 24)) = 8) by decide), if_neg (show ¬ (((7 : Fin 24)) = 22) by decide), if_neg (show ¬ (((7 : Fin 24)) = 23) by decide), if_neg (show ¬ (((8 : Fin 24)) = 7) by decide), if_neg (show ¬ (((8 : Fin 24)) = 22) by decide), if_neg (show ¬ (((8 : Fin 24)) = 23) by decide), if_neg (show ¬ (((22 : Fin 24)) = 7) by decide), if_neg (show ¬ (((22 : Fin 24)) = 8) by decide), if_neg (show ¬ (((22 : Fin 24)) = 23) by decide), if_neg (show ¬ (((23 : Fin 24)) = 7) by decide), if_neg (show ¬ (((23 : Fin 24)) = 8) by decide), if_neg (show ¬ (((23 : Fin 24)) = 22) by decide)]
    simp only [ei]; push_cast; ring
  by_cases hj23 : j = 23
  · subst hj23
    simp only [if_true, if_neg (show ¬ (((7 : Fin 24)) = 8) by decide), if_neg (show ¬ (((7 : Fin 24)) = 22) by decide), if_neg (show ¬ (((7 : Fin 24)) = 23) by decide), if_neg (show ¬ (((8 : Fin 24)) = 7) by decide), if_neg (show ¬ (((8 : Fin 24)) = 22) by decide), if_neg (show ¬ (((8 : Fin 24)) = 23) by decide), if_neg (show ¬ (((22 : Fin 24)) = 7) by decide), if_neg (show ¬ (((22 : Fin 24)) = 8) by decide), if_neg (show ¬ (((22 : Fin 24)) = 23) by decide), if_neg (show ¬ (((23 : Fin 24)) = 7) by decide), if_neg (show ¬ (((23 : Fin 24)) = 8) by decide), if_neg (show ¬ (((23 : Fin 24)) = 22) by decide)]
    simp only [dg]; push_cast; ring
  simp only [hj7, hj8, hj22, hj23, Ne.symm hj22, Ne.symm hj23, if_false]
  push_cast; ring

noncomputable def realification (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun r c => Fin.addCases
    (fun a => Fin.addCases (fun b => (residual h a b).re)
      (fun b => -(residual h a b).im) c)
    (fun a => Fin.addCases (fun b => (residual h a b).im)
      (fun b => (residual h a b).re) c) r

theorem real_r22 (h : ℝ) (j : Fin (24+24)) : realification h 22 j =
    if j = 8 then c8 h else if j = 22 then dg h else if j = 31 then -e7 h else if j = 47 then -ei h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 22 b).re)
    (fun b : Fin 24 => -(residual h 22 b).im) j = _
  fin_cases j <;> norm_num [realification, residual_r22, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

theorem real_r46 (h : ℝ) (j : Fin (24+24)) : realification h 46 j =
    if j = 7 then e7 h else if j = 23 then ei h else if j = 32 then c8 h else if j = 46 then dg h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 22 b).im)
    (fun b : Fin 24 => (residual h 22 b).re) j = _
  fin_cases j <;> norm_num [realification, residual_r22, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

theorem real_r23 (h : ℝ) (j : Fin (24+24)) : realification h 23 j =
    if j = 7 then -c8 h else if j = 23 then dg h else if j = 32 then -e7 h else if j = 46 then ei h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 23 b).re)
    (fun b : Fin 24 => -(residual h 23 b).im) j = _
  fin_cases j <;> norm_num [realification, residual_r23, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

theorem real_r47 (h : ℝ) (j : Fin (24+24)) : realification h 47 j =
    if j = 8 then e7 h else if j = 22 then -ei h else if j = 31 then -c8 h else if j = 47 then dg h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 23 b).im)
    (fun b : Fin 24 => (residual h 23 b).re) j = _
  fin_cases j <;> norm_num [realification, residual_r23, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

/-! ## The frozen certificate rows (kernel-decided list identities, all 48 columns). -/

noncomputable def q22_8 (z : ℝ) : ℝ := (1224)*z^2 + (-1680)*z^4 + (-31944)*z^6 + (-58080)*z^8 + (-31944)*z^10 + (-1680)*z^12 + (1224)*z^14
noncomputable def q22_22 (z : ℝ) : ℝ := (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16
noncomputable def q22_31 (z : ℝ) : ℝ := (-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14
noncomputable def q22_47 (z : ℝ) : ℝ := (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14
noncomputable def q46_7 (z : ℝ) : ℝ := (4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14
noncomputable def q46_23 (z : ℝ) : ℝ := (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14
noncomputable def q46_32 (z : ℝ) : ℝ := (1224)*z^2 + (-1680)*z^4 + (-31944)*z^6 + (-58080)*z^8 + (-31944)*z^10 + (-1680)*z^12 + (1224)*z^14
noncomputable def q46_46 (z : ℝ) : ℝ := (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16
noncomputable def q23_7 (z : ℝ) : ℝ := (-1224)*z^2 + (1680)*z^4 + (31944)*z^6 + (58080)*z^8 + (31944)*z^10 + (1680)*z^12 + (-1224)*z^14
noncomputable def q23_23 (z : ℝ) : ℝ := (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16
noncomputable def q23_32 (z : ℝ) : ℝ := (-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14
noncomputable def q23_46 (z : ℝ) : ℝ := (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14
noncomputable def q47_8 (z : ℝ) : ℝ := (4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14
noncomputable def q47_22 (z : ℝ) : ℝ := (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14
noncomputable def q47_31 (z : ℝ) : ℝ := (-1224)*z^2 + (1680)*z^4 + (31944)*z^6 + (58080)*z^8 + (31944)*z^10 + (1680)*z^12 + (-1224)*z^14
noncomputable def q47_47 (z : ℝ) : ℝ := (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16

theorem q_list22 : ∀ j : Fin (24+24), B557.pget B016.Q016 22 j.val =
    if j = 8 then [0, 0, 1224, 0, -1680, 0, -31944, 0, -58080, 0, -31944, 0, -1680, 0, 1224, 0, 0] else if j = 22 then [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] else if j = 31 then [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] else if j = 47 then [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] else [] := by
  decide +kernel

theorem q_list46 : ∀ j : Fin (24+24), B557.pget B016.Q016 46 j.val =
    if j = 7 then [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] else if j = 23 then [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] else if j = 32 then [0, 0, 1224, 0, -1680, 0, -31944, 0, -58080, 0, -31944, 0, -1680, 0, 1224, 0, 0] else if j = 46 then [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] else [] := by
  decide +kernel

theorem q_list23 : ∀ j : Fin (24+24), B557.pget B016.Q016 23 j.val =
    if j = 7 then [0, 0, -1224, 0, 1680, 0, 31944, 0, 58080, 0, 31944, 0, 1680, 0, -1224, 0, 0] else if j = 23 then [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] else if j = 32 then [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] else if j = 46 then [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] else [] := by
  decide +kernel

theorem q_list47 : ∀ j : Fin (24+24), B557.pget B016.Q016 47 j.val =
    if j = 8 then [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] else if j = 22 then [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] else if j = 31 then [0, 0, -1224, 0, 1680, 0, 31944, 0, 58080, 0, 31944, 0, 1680, 0, -1224, 0, 0] else if j = 47 then [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] else [] := by
  decide +kernel

theorem pev_l0 (z : ℝ) : B557.pev [0, 0, -1224, 0, 1680, 0, 31944, 0, 58080, 0, 31944, 0, 1680, 0, -1224, 0, 0] z = (-1224)*z^2 + (1680)*z^4 + (31944)*z^6 + (58080)*z^8 + (31944)*z^10 + (1680)*z^12 + (-1224)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l1 (z : ℝ) : B557.pev [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] z = (-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l2 (z : ℝ) : B557.pev [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] z = (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l3 (z : ℝ) : B557.pev [0, 0, 1224, 0, -1680, 0, -31944, 0, -58080, 0, -31944, 0, -1680, 0, 1224, 0, 0] z = (1224)*z^2 + (-1680)*z^4 + (-31944)*z^6 + (-58080)*z^8 + (-31944)*z^10 + (-1680)*z^12 + (1224)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l4 (z : ℝ) : B557.pev [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] z = (4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l5 (z : ℝ) : B557.pev [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] z = (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l6 (z : ℝ) : B557.pev [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] z = (297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem q_row22 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 22 j.val) z =
    if j = 8 then ((1224)*z^2 + (-1680)*z^4 + (-31944)*z^6 + (-58080)*z^8 + (-31944)*z^10 + (-1680)*z^12 + (1224)*z^14) else if j = 22 then ((297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16) else if j = 31 then ((-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14) else if j = 47 then ((4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14) else 0 := by
  rw [q_list22]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, pev_l5, pev_l6, B557.pev_nil]

theorem q_row46 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 46 j.val) z =
    if j = 7 then ((4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14) else if j = 23 then ((-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14) else if j = 32 then ((1224)*z^2 + (-1680)*z^4 + (-31944)*z^6 + (-58080)*z^8 + (-31944)*z^10 + (-1680)*z^12 + (1224)*z^14) else if j = 46 then ((297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16) else 0 := by
  rw [q_list46]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, pev_l5, pev_l6, B557.pev_nil]

theorem q_row23 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 23 j.val) z =
    if j = 7 then ((-1224)*z^2 + (1680)*z^4 + (31944)*z^6 + (58080)*z^8 + (31944)*z^10 + (1680)*z^12 + (-1224)*z^14) else if j = 23 then ((297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16) else if j = 32 then ((-4320)*z^2 + (-37440)*z^4 + (-118560)*z^6 + (-170880)*z^8 + (-118560)*z^10 + (-37440)*z^12 + (-4320)*z^14) else if j = 46 then ((-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14) else 0 := by
  rw [q_list23]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, pev_l5, pev_l6, B557.pev_nil]

theorem q_row47 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 47 j.val) z =
    if j = 8 then ((4320)*z^2 + (37440)*z^4 + (118560)*z^6 + (170880)*z^8 + (118560)*z^10 + (37440)*z^12 + (4320)*z^14) else if j = 22 then ((4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14) else if j = 31 then ((-1224)*z^2 + (1680)*z^4 + (31944)*z^6 + (58080)*z^8 + (31944)*z^10 + (1680)*z^12 + (-1224)*z^14) else if j = 47 then ((297)*z^0 + (13587)*z^2 + (102490)*z^4 + (263517)*z^6 + (346138)*z^8 + (263517)*z^10 + (102490)*z^12 + (13587)*z^14 + (297)*z^16) else 0 := by
  rw [q_list47]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, pev_l5, pev_l6, B557.pev_nil]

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

theorem clear0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (c8 (2 * z / (1 + z ^ 2))) = q22_8 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  have ha : a (2 * z / (1 + z ^ 2)) = -2 * ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 /
      ((3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2)) := by
    simp only [a, hp, hq]
  simp only [dg, ei, e7, c8, ha, hp, hs, hq, scale, q22_8]
  field_simp
  ring

theorem clear1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (dg (2 * z / (1 + z ^ 2))) = q22_22 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  have ha : a (2 * z / (1 + z ^ 2)) = -2 * ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 /
      ((3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2)) := by
    simp only [a, hp, hq]
  simp only [dg, ei, e7, c8, ha, hp, hs, hq, scale, q22_22]
  field_simp
  ring

theorem clear2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (-e7 (2 * z / (1 + z ^ 2))) = q22_31 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  have ha : a (2 * z / (1 + z ^ 2)) = -2 * ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 /
      ((3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2)) := by
    simp only [a, hp, hq]
  simp only [dg, ei, e7, c8, ha, hp, hs, hq, scale, q22_31]
  field_simp
  ring

theorem clear3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (-ei (2 * z / (1 + z ^ 2))) = q22_47 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  have ha : a (2 * z / (1 + z ^ 2)) = -2 * ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 /
      ((3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2)) := by
    simp only [a, hp, hq]
  simp only [dg, ei, e7, c8, ha, hp, hs, hq, scale, q22_47]
  field_simp
  ring

theorem clear4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (e7 (2 * z / (1 + z ^ 2))) = q46_7 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  have ha : a (2 * z / (1 + z ^ 2)) = -2 * ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 /
      ((3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2)) := by
    simp only [a, hp, hq]
  simp only [dg, ei, e7, c8, ha, hp, hs, hq, scale, q46_7]
  field_simp
  ring

theorem clear5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (ei (2 * z / (1 + z ^ 2))) = q46_23 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  have ha : a (2 * z / (1 + z ^ 2)) = -2 * ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 /
      ((3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2)) := by
    simp only [a, hp, hq]
  simp only [dg, ei, e7, c8, ha, hp, hs, hq, scale, q46_23]
  field_simp
  ring

theorem clear6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (-c8 (2 * z / (1 + z ^ 2))) = q23_7 z := by
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  have ha : a (2 * z / (1 + z ^ 2)) = -2 * ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 /
      ((3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2)) := by
    simp only [a, hp, hq]
  simp only [dg, ei, e7, c8, ha, hp, hs, hq, scale, q23_7]
  field_simp
  ring

theorem row_reduced (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i : ℕ) (hi : i = 22 ∨ i = 46 ∨ i = 23 ∨ i = 47)
    (j : Fin (24 + 24)) (hi' : i < 24 + 24) :
    B557.pev (B557.pget B016.Q016 i j.val) z =
      scale z * realification (2 * z / (1 + z ^ 2)) ⟨i, hi'⟩ j := by
  rcases hi with rfl | rfl | rfl | rfl
  · change _ = scale z * realification (2 * z / (1 + z ^ 2)) (22 : Fin (24+24)) j
    rw [q_row22, real_r22]
    simp only [mul_ite, mul_zero, clear0 z hz0 hz1, clear1 z hz0 hz1, clear2 z hz0 hz1, clear3 z hz0 hz1, clear4 z hz0 hz1, clear5 z hz0 hz1, clear6 z hz0 hz1, q22_8, q22_22, q22_31, q22_47, q46_7, q46_23, q46_32, q46_46, q23_7, q23_23, q23_32, q23_46, q47_8, q47_22, q47_31, q47_47]
  · change _ = scale z * realification (2 * z / (1 + z ^ 2)) (46 : Fin (24+24)) j
    rw [q_row46, real_r46]
    simp only [mul_ite, mul_zero, clear0 z hz0 hz1, clear1 z hz0 hz1, clear2 z hz0 hz1, clear3 z hz0 hz1, clear4 z hz0 hz1, clear5 z hz0 hz1, clear6 z hz0 hz1, q22_8, q22_22, q22_31, q22_47, q46_7, q46_23, q46_32, q46_46, q23_7, q23_23, q23_32, q23_46, q47_8, q47_22, q47_31, q47_47]
  · change _ = scale z * realification (2 * z / (1 + z ^ 2)) (23 : Fin (24+24)) j
    rw [q_row23, real_r23]
    simp only [mul_ite, mul_zero, clear0 z hz0 hz1, clear1 z hz0 hz1, clear2 z hz0 hz1, clear3 z hz0 hz1, clear4 z hz0 hz1, clear5 z hz0 hz1, clear6 z hz0 hz1, q22_8, q22_22, q22_31, q22_47, q46_7, q46_23, q46_32, q46_46, q23_7, q23_23, q23_32, q23_46, q47_8, q47_22, q47_31, q47_47]
  · change _ = scale z * realification (2 * z / (1 + z ^ 2)) (47 : Fin (24+24)) j
    rw [q_row47, real_r47]
    simp only [mul_ite, mul_zero, clear0 z hz0 hz1, clear1 z hz0 hz1, clear2 z hz0 hz1, clear3 z hz0 hz1, clear4 z hz0 hz1, clear5 z hz0 hz1, clear6 z hz0 hz1, q22_8, q22_22, q22_31, q22_47, q46_7, q46_23, q46_32, q46_46, q23_7, q23_23, q23_32, q23_46, q47_8, q47_22, q47_31, q47_47]

theorem literal_tail016_row_22
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 22 ∨ i.val = 46) :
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
  have key := row_reduced z hz0 hz1 i.val (by omega) j i.isLt
  exact key

theorem literal_tail016_row_23
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 23 ∨ i.val = 47) :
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
  have key := row_reduced z hz0 hz1 i.val (by omega) j i.isLt
  exact key

end CPhysTail016Rows22_23Clearing240
