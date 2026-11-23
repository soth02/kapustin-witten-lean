import Dense14Row38Structural658
import Dense14CorrectionSeed657
import Dense14ModeRows657
import Dense14PhysicalRows657
set_option autoImplicit false
open scoped Matrix BigOperators
namespace Dense14Structural657

noncomputable def p38_3 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7 - l.val) * (v38_3 l : ℝ)

noncomputable def p38_13 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7 - l.val) * (v38_13 l : ℝ)

noncomputable def p38_17 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7 - l.val) * (v38_17 l : ℝ)

noncomputable def p38_18 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7 - l.val) * (v38_18 l : ℝ)

noncomputable def p38_24 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7 - l.val) * (v38_24 l : ℝ)

noncomputable def p38_33 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7 - l.val) * (v38_33 l : ℝ)

noncomputable def p38_38 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7 - l.val) * (v38_38 l : ℝ)

noncomputable def p38_40 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7 - l.val) * (v38_40 l : ℝ)

noncomputable def p3_3 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7 - l.val) * (v3_3 l : ℝ)

noncomputable def p3_13 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7 - l.val) * (v3_13 l : ℝ)

noncomputable def p3_18 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7 - l.val) * (v3_18 l : ℝ)

noncomputable def p3_33 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7 - l.val) * (v3_33 l : ℝ)

noncomputable def p18_18 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7 - l.val) * (v18_18 l : ℝ)

noncomputable def p18_33 (z : ℝ) : ℝ := ∑ l : Fin 8, (e z) ^ l.val * (d z) ^ (7 - l.val) * (v18_33 l : ℝ)

noncomputable def bp38_3 (z : ℝ) : ℝ := ∑ l : Fin 8, 2 * (l.val : ℝ) * (e z) ^ (l.val - 1) * (d z) ^ (8 - l.val) * (v38_3 l : ℝ)

noncomputable def bp38_13 (z : ℝ) : ℝ := ∑ l : Fin 8, 2 * (l.val : ℝ) * (e z) ^ (l.val - 1) * (d z) ^ (8 - l.val) * (v38_13 l : ℝ)

noncomputable def bp38_17 (z : ℝ) : ℝ := ∑ l : Fin 8, 2 * (l.val : ℝ) * (e z) ^ (l.val - 1) * (d z) ^ (8 - l.val) * (v38_17 l : ℝ)

noncomputable def bp38_18 (z : ℝ) : ℝ := ∑ l : Fin 8, 2 * (l.val : ℝ) * (e z) ^ (l.val - 1) * (d z) ^ (8 - l.val) * (v38_18 l : ℝ)

noncomputable def bp38_24 (z : ℝ) : ℝ := ∑ l : Fin 8, 2 * (l.val : ℝ) * (e z) ^ (l.val - 1) * (d z) ^ (8 - l.val) * (v38_24 l : ℝ)

noncomputable def bp38_33 (z : ℝ) : ℝ := ∑ l : Fin 8, 2 * (l.val : ℝ) * (e z) ^ (l.val - 1) * (d z) ^ (8 - l.val) * (v38_33 l : ℝ)

noncomputable def bp38_38 (z : ℝ) : ℝ := ∑ l : Fin 8, 2 * (l.val : ℝ) * (e z) ^ (l.val - 1) * (d z) ^ (8 - l.val) * (v38_38 l : ℝ)

noncomputable def bp38_40 (z : ℝ) : ℝ := ∑ l : Fin 8, 2 * (l.val : ℝ) * (e z) ^ (l.val - 1) * (d z) ^ (8 - l.val) * (v38_40 l : ℝ)

theorem A48_3_3 (z : ℝ) : A48 z 3 3 = p3_3 z := by
  simp only [A48, p3_3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_3_3]

theorem A48_3_13 (z : ℝ) : A48 z 3 13 = p3_13 z := by
  simp only [A48, p3_13, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_3_13]

theorem A48_3_17 (z : ℝ) : A48 z 3 17 = p3_13 z := by
  simp only [A48, p3_13, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_3_17]

theorem A48_3_18 (z : ℝ) : A48 z 3 18 = p3_18 z := by
  simp only [A48, p3_18, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_3_18]

theorem A48_3_24 (z : ℝ) : A48 z 3 24 = p3_3 z := by
  simp only [A48, p3_3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_3_24]

theorem A48_3_33 (z : ℝ) : A48 z 3 33 = p3_33 z := by
  simp only [A48, p3_33, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_3_33]

theorem A48_3_38 (z : ℝ) : A48 z 3 38 = p38_3 z := by
  simp only [A48, p38_3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_3_38]

theorem A48_3_40 (z : ℝ) : A48 z 3 40 = p3_13 z := by
  simp only [A48, p3_13, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_3_40]

theorem A48_13_3 (z : ℝ) : A48 z 13 3 = p3_13 z := by
  simp only [A48, p3_13, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_13_3]

theorem A48_13_13 (z : ℝ) : A48 z 13 13 = p38_38 z := by
  simp only [A48, p38_38, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_13_13]

theorem A48_13_17 (z : ℝ) : A48 z 13 17 = p38_38 z := by
  simp only [A48, p38_38, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_13_17]

theorem A48_13_18 (z : ℝ) : A48 z 13 18 = p38_33 z := by
  simp only [A48, p38_33, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_13_18]

theorem A48_13_24 (z : ℝ) : A48 z 13 24 = p3_13 z := by
  simp only [A48, p3_13, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_13_24]

theorem A48_13_33 (z : ℝ) : A48 z 13 33 = p38_18 z := by
  simp only [A48, p38_18, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_13_33]

theorem A48_13_38 (z : ℝ) : A48 z 13 38 = p38_13 z := by
  simp only [A48, p38_13, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_13_38]

theorem A48_13_40 (z : ℝ) : A48 z 13 40 = p38_38 z := by
  simp only [A48, p38_38, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_13_40]

theorem A48_17_3 (z : ℝ) : A48 z 17 3 = p3_13 z := by
  simp only [A48, p3_13, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_17_3]

theorem A48_17_13 (z : ℝ) : A48 z 17 13 = p38_38 z := by
  simp only [A48, p38_38, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_17_13]

theorem A48_17_17 (z : ℝ) : A48 z 17 17 = p38_38 z := by
  simp only [A48, p38_38, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_17_17]

theorem A48_17_18 (z : ℝ) : A48 z 17 18 = p38_33 z := by
  simp only [A48, p38_33, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_17_18]

theorem A48_17_24 (z : ℝ) : A48 z 17 24 = p3_13 z := by
  simp only [A48, p3_13, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_17_24]

theorem A48_17_33 (z : ℝ) : A48 z 17 33 = p38_18 z := by
  simp only [A48, p38_18, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_17_33]

theorem A48_17_38 (z : ℝ) : A48 z 17 38 = p38_13 z := by
  simp only [A48, p38_13, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_17_38]

theorem A48_17_40 (z : ℝ) : A48 z 17 40 = p38_38 z := by
  simp only [A48, p38_38, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_17_40]

theorem A48_18_3 (z : ℝ) : A48 z 18 3 = p3_18 z := by
  simp only [A48, p3_18, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_18_3]

theorem A48_18_13 (z : ℝ) : A48 z 18 13 = p38_33 z := by
  simp only [A48, p38_33, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_18_13]

theorem A48_18_17 (z : ℝ) : A48 z 18 17 = p38_33 z := by
  simp only [A48, p38_33, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_18_17]

theorem A48_18_18 (z : ℝ) : A48 z 18 18 = p18_18 z := by
  simp only [A48, p18_18, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_18_18]

theorem A48_18_24 (z : ℝ) : A48 z 18 24 = p3_18 z := by
  simp only [A48, p3_18, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_18_24]

theorem A48_18_33 (z : ℝ) : A48 z 18 33 = p18_33 z := by
  simp only [A48, p18_33, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_18_33]

theorem A48_18_38 (z : ℝ) : A48 z 18 38 = p38_18 z := by
  simp only [A48, p38_18, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_18_38]

theorem A48_18_40 (z : ℝ) : A48 z 18 40 = p38_33 z := by
  simp only [A48, p38_33, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_18_40]

theorem A48_24_3 (z : ℝ) : A48 z 24 3 = p3_3 z := by
  simp only [A48, p3_3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_24_3]

theorem A48_24_13 (z : ℝ) : A48 z 24 13 = p3_13 z := by
  simp only [A48, p3_13, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_24_13]

theorem A48_24_17 (z : ℝ) : A48 z 24 17 = p3_13 z := by
  simp only [A48, p3_13, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_24_17]

theorem A48_24_18 (z : ℝ) : A48 z 24 18 = p3_18 z := by
  simp only [A48, p3_18, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_24_18]

theorem A48_24_24 (z : ℝ) : A48 z 24 24 = p3_3 z := by
  simp only [A48, p3_3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_24_24]

theorem A48_24_33 (z : ℝ) : A48 z 24 33 = p3_33 z := by
  simp only [A48, p3_33, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_24_33]

theorem A48_24_38 (z : ℝ) : A48 z 24 38 = p38_3 z := by
  simp only [A48, p38_3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_24_38]

theorem A48_24_40 (z : ℝ) : A48 z 24 40 = p3_13 z := by
  simp only [A48, p3_13, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_24_40]

theorem A48_33_3 (z : ℝ) : A48 z 33 3 = p3_33 z := by
  simp only [A48, p3_33, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_33_3]

theorem A48_33_13 (z : ℝ) : A48 z 33 13 = p38_18 z := by
  simp only [A48, p38_18, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_33_13]

theorem A48_33_17 (z : ℝ) : A48 z 33 17 = p38_18 z := by
  simp only [A48, p38_18, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_33_17]

theorem A48_33_18 (z : ℝ) : A48 z 33 18 = p18_33 z := by
  simp only [A48, p18_33, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_33_18]

theorem A48_33_24 (z : ℝ) : A48 z 33 24 = p3_33 z := by
  simp only [A48, p3_33, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_33_24]

theorem A48_33_33 (z : ℝ) : A48 z 33 33 = p18_18 z := by
  simp only [A48, p18_18, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_33_33]

theorem A48_33_38 (z : ℝ) : A48 z 33 38 = p38_33 z := by
  simp only [A48, p38_33, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_33_38]

theorem A48_33_40 (z : ℝ) : A48 z 33 40 = p38_18 z := by
  simp only [A48, p38_18, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_33_40]

theorem A48_38_3 (z : ℝ) : A48 z 38 3 = p38_3 z := by
  simp only [A48, p38_3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_38_3]

theorem A48_38_13 (z : ℝ) : A48 z 38 13 = p38_13 z := by
  simp only [A48, p38_13, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_38_13]

theorem A48_38_17 (z : ℝ) : A48 z 38 17 = p38_17 z := by
  simp only [A48, p38_17, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_38_17]

theorem A48_38_18 (z : ℝ) : A48 z 38 18 = p38_18 z := by
  simp only [A48, p38_18, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_38_18]

theorem A48_38_24 (z : ℝ) : A48 z 38 24 = p38_24 z := by
  simp only [A48, p38_24, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_38_24]

theorem A48_38_33 (z : ℝ) : A48 z 38 33 = p38_33 z := by
  simp only [A48, p38_33, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_38_33]

theorem A48_38_38 (z : ℝ) : A48 z 38 38 = p38_38 z := by
  simp only [A48, p38_38, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_38_38]

theorem A48_38_40 (z : ℝ) : A48 z 38 40 = p38_40 z := by
  simp only [A48, p38_40, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_38_40]

theorem A48_40_3 (z : ℝ) : A48 z 40 3 = p3_13 z := by
  simp only [A48, p3_13, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_40_3]

theorem A48_40_13 (z : ℝ) : A48 z 40 13 = p38_38 z := by
  simp only [A48, p38_38, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_40_13]

theorem A48_40_17 (z : ℝ) : A48 z 40 17 = p38_38 z := by
  simp only [A48, p38_38, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_40_17]

theorem A48_40_18 (z : ℝ) : A48 z 40 18 = p38_33 z := by
  simp only [A48, p38_33, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_40_18]

theorem A48_40_24 (z : ℝ) : A48 z 40 24 = p3_13 z := by
  simp only [A48, p3_13, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_40_24]

theorem A48_40_33 (z : ℝ) : A48 z 40 33 = p38_18 z := by
  simp only [A48, p38_18, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_40_33]

theorem A48_40_38 (z : ℝ) : A48 z 40 38 = p38_13 z := by
  simp only [A48, p38_13, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_40_38]

theorem A48_40_40 (z : ℝ) : A48 z 40 40 = p38_38 z := by
  simp only [A48, p38_38, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_40_40]

theorem bb_38_3 (z : ℝ) : B48 z 38 3 = bp38_3 z := by
  simp only [B48, bp38_3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_38_3]

theorem bb_38_13 (z : ℝ) : B48 z 38 13 = bp38_13 z := by
  simp only [B48, bp38_13, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_38_13]

theorem bb_38_17 (z : ℝ) : B48 z 38 17 = bp38_17 z := by
  simp only [B48, bp38_17, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_38_17]

theorem bb_38_18 (z : ℝ) : B48 z 38 18 = bp38_18 z := by
  simp only [B48, bp38_18, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_38_18]

theorem bb_38_24 (z : ℝ) : B48 z 38 24 = bp38_24 z := by
  simp only [B48, bp38_24, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_38_24]

theorem bb_38_33 (z : ℝ) : B48 z 38 33 = bp38_33 z := by
  simp only [B48, bp38_33, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_38_33]

theorem bb_38_38 (z : ℝ) : B48 z 38 38 = bp38_38 z := by
  simp only [B48, bp38_38, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_38_38]

theorem bb_38_40 (z : ℝ) : B48 z 38 40 = bp38_40 z := by
  simp only [B48, bp38_40, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_38_40]

set_option maxHeartbeats 800000 in
theorem a_row38 (z : ℝ) (j : Fin 48) :
    A48 z 38 j =
      (if j = 3 then p38_3 z else 0) + (if j = 13 then p38_13 z else 0) +
      (if j = 17 then p38_17 z else 0) + (if j = 18 then p38_18 z else 0) +
      (if j = 24 then p38_24 z else 0) + (if j = 33 then p38_33 z else 0) +
      (if j = 38 then p38_38 z else 0) + (if j = 40 then p38_40 z else 0) := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_row38_all,
    mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_irrel,
    Finset.sum_const_zero, p38_3, p38_13, p38_17, p38_18, p38_24, p38_33, p38_38, p38_40]

theorem aa_38_3 (z : ℝ) : (A48 z * A48 z) 38 3 = p38_3 z * p3_3 z + p38_13 z * p3_13 z + p38_17 z * p3_13 z + p38_18 z * p3_18 z + p38_24 z * p3_3 z + p38_33 z * p3_33 z + p38_38 z * p38_3 z + p38_40 z * p3_13 z := by
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun x _ => by rw [a_row38])]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, A48_3_3, A48_13_3, A48_17_3, A48_18_3, A48_24_3, A48_33_3, A48_38_3, A48_40_3]

theorem la_38_3 (z : ℝ) : (Λ * A48 z) 38 3 = 1 * p38_3 z + (-1) * p3_13 z := by
  rw [Matrix.mul_apply]
  simp only [lam_38, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, A48_38_3, A48_13_3]

theorem al_38_3 (z : ℝ) : (A48 z * Λ) 38 3 = p38_3 z * Λ 3 3 + p38_13 z * Λ 13 3 + p38_17 z * Λ 17 3 + p38_18 z * Λ 18 3 + p38_24 z * Λ 24 3 + p38_33 z * Λ 33 3 + p38_38 z * Λ 38 3 + p38_40 z * Λ 40 3 := by
  rw [Matrix.mul_apply]
  simp only [a_row38, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem aa_38_13 (z : ℝ) : (A48 z * A48 z) 38 13 = p38_3 z * p3_13 z + p38_13 z * p38_38 z + p38_17 z * p38_38 z + p38_18 z * p38_33 z + p38_24 z * p3_13 z + p38_33 z * p38_18 z + p38_38 z * p38_13 z + p38_40 z * p38_38 z := by
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun x _ => by rw [a_row38])]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, A48_3_13, A48_13_13, A48_17_13, A48_18_13, A48_24_13, A48_33_13, A48_38_13, A48_40_13]

theorem la_38_13 (z : ℝ) : (Λ * A48 z) 38 13 = 1 * p38_13 z + (-1) * p38_38 z := by
  rw [Matrix.mul_apply]
  simp only [lam_38, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, A48_38_13, A48_13_13]

theorem al_38_13 (z : ℝ) : (A48 z * Λ) 38 13 = p38_3 z * Λ 3 13 + p38_13 z * Λ 13 13 + p38_17 z * Λ 17 13 + p38_18 z * Λ 18 13 + p38_24 z * Λ 24 13 + p38_33 z * Λ 33 13 + p38_38 z * Λ 38 13 + p38_40 z * Λ 40 13 := by
  rw [Matrix.mul_apply]
  simp only [a_row38, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem aa_38_17 (z : ℝ) : (A48 z * A48 z) 38 17 = p38_3 z * p3_13 z + p38_13 z * p38_38 z + p38_17 z * p38_38 z + p38_18 z * p38_33 z + p38_24 z * p3_13 z + p38_33 z * p38_18 z + p38_38 z * p38_17 z + p38_40 z * p38_38 z := by
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun x _ => by rw [a_row38])]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, A48_3_17, A48_13_17, A48_17_17, A48_18_17, A48_24_17, A48_33_17, A48_38_17, A48_40_17]

theorem la_38_17 (z : ℝ) : (Λ * A48 z) 38 17 = 1 * p38_17 z + (-1) * p38_38 z := by
  rw [Matrix.mul_apply]
  simp only [lam_38, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, A48_38_17, A48_13_17]

theorem al_38_17 (z : ℝ) : (A48 z * Λ) 38 17 = p38_3 z * Λ 3 17 + p38_13 z * Λ 13 17 + p38_17 z * Λ 17 17 + p38_18 z * Λ 18 17 + p38_24 z * Λ 24 17 + p38_33 z * Λ 33 17 + p38_38 z * Λ 38 17 + p38_40 z * Λ 40 17 := by
  rw [Matrix.mul_apply]
  simp only [a_row38, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem aa_38_18 (z : ℝ) : (A48 z * A48 z) 38 18 = p38_3 z * p3_18 z + p38_13 z * p38_33 z + p38_17 z * p38_33 z + p38_18 z * p18_18 z + p38_24 z * p3_18 z + p38_33 z * p18_33 z + p38_38 z * p38_18 z + p38_40 z * p38_33 z := by
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun x _ => by rw [a_row38])]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, A48_3_18, A48_13_18, A48_17_18, A48_18_18, A48_24_18, A48_33_18, A48_38_18, A48_40_18]

theorem la_38_18 (z : ℝ) : (Λ * A48 z) 38 18 = 1 * p38_18 z + (-1) * p38_33 z := by
  rw [Matrix.mul_apply]
  simp only [lam_38, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, A48_38_18, A48_13_18]

theorem al_38_18 (z : ℝ) : (A48 z * Λ) 38 18 = p38_3 z * Λ 3 18 + p38_13 z * Λ 13 18 + p38_17 z * Λ 17 18 + p38_18 z * Λ 18 18 + p38_24 z * Λ 24 18 + p38_33 z * Λ 33 18 + p38_38 z * Λ 38 18 + p38_40 z * Λ 40 18 := by
  rw [Matrix.mul_apply]
  simp only [a_row38, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem aa_38_24 (z : ℝ) : (A48 z * A48 z) 38 24 = p38_3 z * p3_3 z + p38_13 z * p3_13 z + p38_17 z * p3_13 z + p38_18 z * p3_18 z + p38_24 z * p3_3 z + p38_33 z * p3_33 z + p38_38 z * p38_24 z + p38_40 z * p3_13 z := by
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun x _ => by rw [a_row38])]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, A48_3_24, A48_13_24, A48_17_24, A48_18_24, A48_24_24, A48_33_24, A48_38_24, A48_40_24]

theorem la_38_24 (z : ℝ) : (Λ * A48 z) 38 24 = 1 * p38_24 z + (-1) * p3_13 z := by
  rw [Matrix.mul_apply]
  simp only [lam_38, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, A48_38_24, A48_13_24]

theorem al_38_24 (z : ℝ) : (A48 z * Λ) 38 24 = p38_3 z * Λ 3 24 + p38_13 z * Λ 13 24 + p38_17 z * Λ 17 24 + p38_18 z * Λ 18 24 + p38_24 z * Λ 24 24 + p38_33 z * Λ 33 24 + p38_38 z * Λ 38 24 + p38_40 z * Λ 40 24 := by
  rw [Matrix.mul_apply]
  simp only [a_row38, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem aa_38_33 (z : ℝ) : (A48 z * A48 z) 38 33 = p38_3 z * p3_33 z + p38_13 z * p38_18 z + p38_17 z * p38_18 z + p38_18 z * p18_33 z + p38_24 z * p3_33 z + p38_33 z * p18_18 z + p38_38 z * p38_33 z + p38_40 z * p38_18 z := by
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun x _ => by rw [a_row38])]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, A48_3_33, A48_13_33, A48_17_33, A48_18_33, A48_24_33, A48_33_33, A48_38_33, A48_40_33]

theorem la_38_33 (z : ℝ) : (Λ * A48 z) 38 33 = 1 * p38_33 z + (-1) * p38_18 z := by
  rw [Matrix.mul_apply]
  simp only [lam_38, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, A48_38_33, A48_13_33]

theorem al_38_33 (z : ℝ) : (A48 z * Λ) 38 33 = p38_3 z * Λ 3 33 + p38_13 z * Λ 13 33 + p38_17 z * Λ 17 33 + p38_18 z * Λ 18 33 + p38_24 z * Λ 24 33 + p38_33 z * Λ 33 33 + p38_38 z * Λ 38 33 + p38_40 z * Λ 40 33 := by
  rw [Matrix.mul_apply]
  simp only [a_row38, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem aa_38_38 (z : ℝ) : (A48 z * A48 z) 38 38 = p38_3 z * p38_3 z + p38_13 z * p38_13 z + p38_17 z * p38_13 z + p38_18 z * p38_18 z + p38_24 z * p38_3 z + p38_33 z * p38_33 z + p38_38 z * p38_38 z + p38_40 z * p38_13 z := by
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun x _ => by rw [a_row38])]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, A48_3_38, A48_13_38, A48_17_38, A48_18_38, A48_24_38, A48_33_38, A48_38_38, A48_40_38]

theorem la_38_38 (z : ℝ) : (Λ * A48 z) 38 38 = 1 * p38_38 z + (-1) * p38_13 z := by
  rw [Matrix.mul_apply]
  simp only [lam_38, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, A48_38_38, A48_13_38]

theorem al_38_38 (z : ℝ) : (A48 z * Λ) 38 38 = p38_3 z * Λ 3 38 + p38_13 z * Λ 13 38 + p38_17 z * Λ 17 38 + p38_18 z * Λ 18 38 + p38_24 z * Λ 24 38 + p38_33 z * Λ 33 38 + p38_38 z * Λ 38 38 + p38_40 z * Λ 40 38 := by
  rw [Matrix.mul_apply]
  simp only [a_row38, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem aa_38_40 (z : ℝ) : (A48 z * A48 z) 38 40 = p38_3 z * p3_13 z + p38_13 z * p38_38 z + p38_17 z * p38_38 z + p38_18 z * p38_33 z + p38_24 z * p3_13 z + p38_33 z * p38_18 z + p38_38 z * p38_40 z + p38_40 z * p38_38 z := by
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun x _ => by rw [a_row38])]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, A48_3_40, A48_13_40, A48_17_40, A48_18_40, A48_24_40, A48_33_40, A48_38_40, A48_40_40]

theorem la_38_40 (z : ℝ) : (Λ * A48 z) 38 40 = 1 * p38_40 z + (-1) * p38_38 z := by
  rw [Matrix.mul_apply]
  simp only [lam_38, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, A48_38_40, A48_13_40]

theorem al_38_40 (z : ℝ) : (A48 z * Λ) 38 40 = p38_3 z * Λ 3 40 + p38_13 z * Λ 13 40 + p38_17 z * Λ 17 40 + p38_18 z * Λ 18 40 + p38_24 z * Λ 24 40 + p38_33 z * Λ 33 40 + p38_38 z * Λ 38 40 + p38_40 z * Λ 40 40 := by
  rw [Matrix.mul_apply]
  simp only [a_row38, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem decode_38_38 : B557.pget B557.P_g3 6 6 = [195781500000000000, 0, 7319493079983000000, 9515617296210000000, 56285321887563992553, 610639851829065429960, -3040333345160363317272, 28805718149103801812856, -155008438671728273550906, 800688830890790450668472, -3302491659569131240403992, 12066666033568110637242760, -37591533961293780136854667, 103005927555637565408776992, -245000101563002297573967712, 510461269377502840624400480, -919993884845868149146343352, 1424443903771573051615290848, -1835608842384852486456496800, 1855075582790388082076416032, -1165932161793612644678701150, -301446674839604028093827344, 2229625997084693367677525104, -3890111584694129442948211056, 4557195223473384794602236388, -3890111584694129442948211056, 2229625997084693367677525104, -301446674839604028093827344, -1165932161793612644678701150, 1855075582790388082076416032, -1835608842384852486456496800, 1424443903771573051615290848, -919993884845868149146343352, 510461269377502840624400480, -245000101563002297573967712, 103005927555637565408776992, -37591533961293780136854667, 12066666033568110637242760, -3302491659569131240403992, 800688830890790450668472, -155008438671728273550906, 28805718149103801812856, -3040333345160363317272, 610639851829065429960, 56285321887563992553, 9515617296210000000, 7319493079983000000, 0, 195781500000000000] := by decide +kernel

theorem q_38_38 (z : ℝ) : Q z 38 38 = B557.pev [195781500000000000, 0, 7319493079983000000, 9515617296210000000, 56285321887563992553, 610639851829065429960, -3040333345160363317272, 28805718149103801812856, -155008438671728273550906, 800688830890790450668472, -3302491659569131240403992, 12066666033568110637242760, -37591533961293780136854667, 103005927555637565408776992, -245000101563002297573967712, 510461269377502840624400480, -919993884845868149146343352, 1424443903771573051615290848, -1835608842384852486456496800, 1855075582790388082076416032, -1165932161793612644678701150, -301446674839604028093827344, 2229625997084693367677525104, -3890111584694129442948211056, 4557195223473384794602236388, -3890111584694129442948211056, 2229625997084693367677525104, -301446674839604028093827344, -1165932161793612644678701150, 1855075582790388082076416032, -1835608842384852486456496800, 1424443903771573051615290848, -919993884845868149146343352, 510461269377502840624400480, -245000101563002297573967712, 103005927555637565408776992, -37591533961293780136854667, 12066666033568110637242760, -3302491659569131240403992, 800688830890790450668472, -155008438671728273550906, 28805718149103801812856, -3040333345160363317272, 610639851829065429960, 56285321887563992553, 9515617296210000000, 7319493079983000000, 0, 195781500000000000] z / 9677875000000000 := by
  simp only [Q, idx, tab, den, Fin.sum_univ_eight, Matrix.cons_val]
  norm_num [decode_38_38, List.idxOf_cons, Fin.coe_ofNat_eq_mod]

set_option maxHeartbeats 800000 in
theorem entry_38_38 (z : ℝ) : Q z 38 38 = Pclear z 38 38 := by
  rw [q_38_38]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, N_imag, iGL_imag, LL_imag, mode_38, la_38_38, al_38_38, aa_38_38, bb_38_38, A48_38_38, lam_3, lam_13, lam_17, lam_18, lam_24, lam_33, lam_38, lam_40, Matrix.one_apply]
  norm_num only [α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [p38_3, v38_3, p38_13, v38_13, p38_17, v38_17, p38_18, v38_18, p38_24, v38_24, p38_33, v38_33, p38_38, v38_38, p38_40, v38_40, p3_3, v3_3, p3_13, v3_13, p3_18, v3_18, p3_33, v3_33, p18_18, v18_18, p18_33, v18_33, bp38_38, Fin.sum_univ_eight, Matrix.cons_val, B557.pev]
  norm_num [Fin.coe_ofNat_eq_mod]
  dsimp only [e, d, b, k]
  ring

end Dense14Structural657
