import Dense14RowsStructural657
import Dense14CorrectionSeed657
import Dense14ModeRows657
set_option autoImplicit false
open scoped Matrix BigOperators
namespace Dense14Structural657

noncomputable def p14_0 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7-l.val) * (v14_0 l : ℝ)

noncomputable def p14_9 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7-l.val) * (v14_9 l : ℝ)

noncomputable def p14_14 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7-l.val) * (v14_14 l : ℝ)

noncomputable def p14_16 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7-l.val) * (v14_16 l : ℝ)

noncomputable def p14_27 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7-l.val) * (v14_27 l : ℝ)

noncomputable def p14_37 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7-l.val) * (v14_37 l : ℝ)

noncomputable def p14_41 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7-l.val) * (v14_41 l : ℝ)

noncomputable def p14_42 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7-l.val) * (v14_42 l : ℝ)

noncomputable def bp14 (z : ℝ) : ℝ := ∑ l : Fin 8, 2 * (l.val : ℝ) * (e z) ^ (l.val-1) * (d z) ^ (8-l.val) * (v14_14 l : ℝ)

set_option maxHeartbeats 800000 in
theorem a_row14 (z : ℝ) (j : Fin 48) : A48 z 14 j = (if j = 0 then p14_0 z else 0) + (if j = 9 then p14_9 z else 0) + (if j = 14 then p14_14 z else 0) + (if j = 16 then p14_16 z else 0) + (if j = 27 then p14_27 z else 0) + (if j = 37 then p14_37 z else 0) + (if j = 41 then p14_41 z else 0) + (if j = 42 then p14_42 z else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_row14_all,
    mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel,
    Finset.sum_const_zero, p14_0, p14_9, p14_14, p14_16, p14_27, p14_37, p14_41, p14_42]

theorem bb_diag14 (z : ℝ) : B48 z 14 14 = bp14 z := by
  simp only [B48, bp14, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight, Cj_row14_all]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [v14_14, Matrix.cons_val]
  norm_num
  <;> ring

theorem aa_diag14 (z : ℝ) : (A48 z * A48 z) 14 14 = (p14_0 z) ^ 2 + (p14_9 z) ^ 2 + (p14_14 z) ^ 2 + (p14_16 z) ^ 2 + (p14_27 z) ^ 2 + (p14_37 z) ^ 2 + (p14_41 z) ^ 2 + (p14_42 z) ^ 2 := by
  rw [Matrix.mul_apply]
  simp only [a_row14, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [A_symm z 0 14, A_symm z 9 14, A_symm z 16 14, A_symm z 27 14, A_symm z 37 14, A_symm z 41 14, A_symm z 42 14]
  norm_num [a_row14, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem la_diag14 (z : ℝ) : (Λ * A48 z) 14 14 = p14_14 z + p14_37 z := by
  rw [Matrix.mul_apply]
  simp only [lam_14, add_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [A_symm z 37 14]
  norm_num [a_row14, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem al_diag14 (z : ℝ) : (A48 z * Λ) 14 14 = p14_14 z + p14_37 z := by
  rw [Matrix.mul_apply]
  simp only [a_row14, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [lam_0, lam_9, lam_14, lam_16, lam_27, lam_37, lam_41, lam_42, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

end Dense14Structural657
