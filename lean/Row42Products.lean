import Row42Core
import Row42Correction
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysUnit557DenseRow18Imag336
open CPhysUnit557DenseRows18Polynomial285

theorem raw_rows42_9 : ∀ l : Fin 8,
    ((raw 0).getD l.val []).getD 7 [] =
      ((raw 0).getD l.val []).getD 1 [] := by
  decide +kernel

theorem cj42_eq9 (l : Fin 8) (j : Fin 48) : Cj l 42 j = Cj l 9 j := by
  rw [cj_row_42, cj_row_9]
  split_ifs
  · exact congrArg (fun xs : List ℚ => (xs.getD
      (([0,9,14,16,27,37,41,42] : List ℕ).idxOf j.val) 0 : ℝ)) (raw_rows42_9 l)
  · rfl

theorem a42_eq9 (z : ℝ) (j : Fin 48) : A48 z 42 j = A48 z 9 j := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj42_eq9]

theorem lambdaA42_zero (z : ℝ) (j : Fin 48) : (Λ * A48 z) 42 j = 0 := by
  rw [lambdaA42, a42_eq9, sub_self]

theorem a42_exterior (z : ℝ) (j : Fin 48)
    (hj : j.val ∉ ([0,9,14,16,27,37,41,42] : List ℕ)) : A48 z 42 j = 0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_row_42,
    if_neg hj, mul_zero, Finset.sum_const_zero]

theorem sum48 (f : Fin 48 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 := by
  simp [Fin.sum_univ_succ]
  ring

theorem sum_group0 (f : Fin 48 → ℝ)
    (hf : ∀ j, j.val ∉ ([0,9,14,16,27,37,41,42] : List ℕ) → f j = 0) :
    ∑ j, f j = f 0 + f 9 + f 14 + f 16 + f 27 + f 37 + f 41 + f 42 := by
  rw [sum48]
  have h1 : f 1 = 0 := hf 1 (by decide +kernel)
  have h2 : f 2 = 0 := hf 2 (by decide +kernel)
  have h3 : f 3 = 0 := hf 3 (by decide +kernel)
  have h4 : f 4 = 0 := hf 4 (by decide +kernel)
  have h5 : f 5 = 0 := hf 5 (by decide +kernel)
  have h6 : f 6 = 0 := hf 6 (by decide +kernel)
  have h7 : f 7 = 0 := hf 7 (by decide +kernel)
  have h8 : f 8 = 0 := hf 8 (by decide +kernel)
  have h10 : f 10 = 0 := hf 10 (by decide +kernel)
  have h11 : f 11 = 0 := hf 11 (by decide +kernel)
  have h12 : f 12 = 0 := hf 12 (by decide +kernel)
  have h13 : f 13 = 0 := hf 13 (by decide +kernel)
  have h15 : f 15 = 0 := hf 15 (by decide +kernel)
  have h17 : f 17 = 0 := hf 17 (by decide +kernel)
  have h18 : f 18 = 0 := hf 18 (by decide +kernel)
  have h19 : f 19 = 0 := hf 19 (by decide +kernel)
  have h20 : f 20 = 0 := hf 20 (by decide +kernel)
  have h21 : f 21 = 0 := hf 21 (by decide +kernel)
  have h22 : f 22 = 0 := hf 22 (by decide +kernel)
  have h23 : f 23 = 0 := hf 23 (by decide +kernel)
  have h24 : f 24 = 0 := hf 24 (by decide +kernel)
  have h25 : f 25 = 0 := hf 25 (by decide +kernel)
  have h26 : f 26 = 0 := hf 26 (by decide +kernel)
  have h28 : f 28 = 0 := hf 28 (by decide +kernel)
  have h29 : f 29 = 0 := hf 29 (by decide +kernel)
  have h30 : f 30 = 0 := hf 30 (by decide +kernel)
  have h31 : f 31 = 0 := hf 31 (by decide +kernel)
  have h32 : f 32 = 0 := hf 32 (by decide +kernel)
  have h33 : f 33 = 0 := hf 33 (by decide +kernel)
  have h34 : f 34 = 0 := hf 34 (by decide +kernel)
  have h35 : f 35 = 0 := hf 35 (by decide +kernel)
  have h36 : f 36 = 0 := hf 36 (by decide +kernel)
  have h38 : f 38 = 0 := hf 38 (by decide +kernel)
  have h39 : f 39 = 0 := hf 39 (by decide +kernel)
  have h40 : f 40 = 0 := hf 40 (by decide +kernel)
  have h43 : f 43 = 0 := hf 43 (by decide +kernel)
  have h44 : f 44 = 0 := hf 44 (by decide +kernel)
  have h45 : f 45 = 0 := hf 45 (by decide +kernel)
  have h46 : f 46 = 0 := hf 46 (by decide +kernel)
  have h47 : f 47 = 0 := hf 47 (by decide +kernel)
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h10, h11, h12, h13, h15, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h28, h29, h30, h31, h32, h33, h34, h35, h36, h38, h39, h40, h43, h44, h45, h46, h47, add_zero, zero_add]

theorem aLambda42 (z : ℝ) (j : Fin 48) :
    (A48 z * Λ) 42 j =
      A48 z 42 0 * Λ 0 j + A48 z 42 9 * Λ 9 j +
      A48 z 42 14 * Λ 14 j + A48 z 42 16 * Λ 16 j +
      A48 z 42 27 * Λ 27 j + A48 z 42 37 * Λ 37 j +
      A48 z 42 41 * Λ 41 j + A48 z 42 42 * Λ 42 j := by
  rw [Matrix.mul_apply]
  apply sum_group0
  intro t ht
  rw [a42_exterior z t ht, zero_mul]

theorem aSquare42 (z : ℝ) (j : Fin 48) :
    (A48 z * A48 z) 42 j =
      A48 z 42 0 * A48 z 0 j + A48 z 42 9 * A48 z 9 j +
      A48 z 42 14 * A48 z 14 j + A48 z 42 16 * A48 z 16 j +
      A48 z 42 27 * A48 z 27 j + A48 z 42 37 * A48 z 37 j +
      A48 z 42 41 * A48 z 41 j + A48 z 42 42 * A48 z 42 j := by
  rw [Matrix.mul_apply]
  apply sum_group0
  intro t ht
  rw [a42_exterior z t ht, zero_mul]

end CPhysUnit557DenseRow18Imag336
