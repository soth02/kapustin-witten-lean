import Input3FibreRelations
import GmOffDiagJump166
import Mathlib.Tactic.Module

open GmOffDiagSym159 Input3SeparatedKernel Input3Clifford
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3FibreODE

theorem H_square (n : Lattice) : Hn n * Hn n = ((lam n : ℂ)^2) • (1 : M24) := by
  let U := ∑ j : Fin 3, (xi n j : ℂ) • Jc j
  have hs : U * U = -(∑ j : Fin 3, (xi n j : ℂ)^2) • (1 : M24) := by
    simp only [U, Fin.sum_univ_three, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      J_square, J_cross 1 0 (by decide), J_cross 2 0 (by decide), J_cross 2 1 (by decide)]
    module
  change (-Complex.I • U) * (-Complex.I • U) = _
  rw [Matrix.smul_mul, Matrix.mul_smul, hs, smul_smul, smul_smul]
  have hL : (lam n : ℂ)^2 = ∑ j : Fin 3, (xi n j : ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (Finset.sum_nonneg (fun (j : Fin 3) _ => sq_nonneg (xi n j))))
  rw [hL]
  congr 1
  linear_combination -(∑ j : Fin 3, (xi n j : ℂ)^2) * Complex.I_mul_I

theorem H_as_T (n : Lattice) (hn : n ≠ 0) : Hn n = (lam n : ℂ) • Tn n := by
  have h : (lam n : ℂ) ≠ 0 := by exact_mod_cast (GmOffDiagJump166.lam_pos166 n hn).ne'
  simp [Tn, smul_smul, h]

theorem H_T (n : Lattice) (hn : n ≠ 0) : Hn n * Tn n = (lam n : ℂ) • (1 : M24) := by
  have h : (lam n : ℂ) ≠ 0 := by exact_mod_cast (GmOffDiagJump166.lam_pos166 n hn).ne'
  rw [Tn, Matrix.mul_smul, H_square, smul_smul, Complex.ofReal_inv]
  congr 1; field_simp; ring

theorem T_flip (n : Lattice) (a : ℕ) (ha : a=1 ∨ a=2) :
    Tn n * Ec a = Ec (-(a:ℤ)) * Tn n ∧ Tn n * Ec (-(a:ℤ)) = Ec a * Tn n := by
  constructor <;> simp only [Tn, Hn, Fin.sum_univ_three, Matrix.smul_mul,
    Matrix.mul_smul, add_mul, mul_add, (J_flip 0 a ha).1, (J_flip 1 a ha).1,
    (J_flip 2 a ha).1, (J_flip 0 a ha).2, (J_flip 1 a ha).2, (J_flip 2 a ha).2]

theorem A_TE (n : Lattice) (a : ℕ) (ha : a=1 ∨ a=2) :
    Ac * (Tn n * Ec a) = -(a : ℂ) • (Tn n * Ec a) := by
  rw [(T_flip n a ha).1, ← mul_assoc, (A_eigen a ha).2, Matrix.smul_mul]

theorem H_ET (n : Lattice) (hn : n ≠ 0) (a : ℕ) (ha : a=1 ∨ a=2) :
    Hn n * (Ec a * Tn n) = (lam n : ℂ) • Ec (-(a:ℤ)) := by
  rw [← (T_flip n a ha).2, ← mul_assoc, H_T n hn, Matrix.smul_mul, one_mul]

theorem operator_blk (n : Lattice) (hn : n ≠ 0) (a : ℕ) (ha : a=1 ∨ a=2)
    (y p q r t : ℝ) (hy : 0 < y) :
    ((y⁻¹ : ℝ) : ℂ) • mult 4 (blk n a p q r t) n y =
      blk n a (a/y*p + lam n*r) (a/y*q + lam n*t)
        (lam n*p-a/y*r) (lam n*q-a/y*t) := by
  rw [(mult159 _ _ _).2.2.2.2]
  have h1 := (A_eigen a ha).1
  have h2 := (A_eigen a ha).2
  have h3 : Ac * (Ec a * Tn n) = (a : ℂ) • (Ec a * Tn n) := by
    rw [← mul_assoc, h1, Matrix.smul_mul]
  have h4 := A_TE n a ha
  have g1 : Hn n * Ec a = (lam n : ℂ) • (Tn n * Ec a) := by
    rw [H_as_T n hn, Matrix.smul_mul]
  have g2 := H_ET n hn a ha
  have g3 : Hn n * (Tn n * Ec a) = (lam n : ℂ) • Ec a := by
    rw [← mul_assoc, H_T n hn, Matrix.smul_mul, one_mul]
  have g4 : Hn n * Ec (-(a:ℤ)) = (lam n : ℂ) • (Ec a * Tn n) := by
    rw [H_as_T n hn, Matrix.smul_mul, (T_flip n a ha).2]
  simp only [blk, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    h1, h2, h3, h4, g1, g2, g3, g4]
  push_cast
  match_scalars <;> field_simp [(Complex.ofReal_ne_zero.mpr hy.ne')] <;> ring

end Input3FibreODE
