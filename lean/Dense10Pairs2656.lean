import Dense10Correction656
set_option autoImplicit false
open KWCPhys363 CPhysUnit557Rows10_11Clearing272 CPhysUnit557ModeBlockCompression275
open scoped Matrix BigOperators
namespace CPhysUnit557Dense10Polynomial656

theorem pairC_2_2 (l : Fin 8) : Cq l 2 2 = ([(3493 / 1000000 : ℚ), (19 / 15625 : ℚ), (-541 / 1000000 : ℚ), (79 / 500000 : ℚ), (-41 / 1000000 : ℚ), (1 / 100000 : ℚ), (-3 / 1000000 : ℚ), (1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_2_2 (z : ℝ) : A48 z 2 2 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 2 2 = (3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 2 2 = (19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_2_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 2 2 = (-541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 2 2 = (79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_2_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 2 2 = (-41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 2 2 = (1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_2_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 2 2 = (-3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 2 2 = (1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_2_4 (l : Fin 8) : Cq l 2 4 = ([(-3493 / 1000000 : ℚ), (-19 / 15625 : ℚ), (541 / 1000000 : ℚ), (-79 / 500000 : ℚ), (41 / 1000000 : ℚ), (-1 / 100000 : ℚ), (3 / 1000000 : ℚ), (-1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_2_4 (z : ℝ) : A48 z 2 4 = (-3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 2 4 = (-3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 2 4 = (-19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_2_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 2 4 = (541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 2 4 = (-79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_2_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 2 4 = (41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 2 4 = (-1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_2_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 2 4 = (3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 2 4 = (-1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_2_11 (l : Fin 8) : Cq l 2 11 = ([(-4141 / 500000 : ℚ), (-3469 / 1000000 : ℚ), (303 / 200000 : ℚ), (-7 / 15625 : ℚ), (59 / 500000 : ℚ), (-3 / 100000 : ℚ), (7 / 1000000 : ℚ), (-1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_2_11 (z : ℝ) : A48 z 2 11 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 2 11 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_2_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 2 11 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 2 11 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_2_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 2 11 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_2_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 2 11 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_2_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 2 11 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_2_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 2 11 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 2 11 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_2_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_2_12 (l : Fin 8) : Cq l 2 12 = ([(-8809 / 500000 : ℚ), (-7391 / 1000000 : ℚ), (3223 / 1000000 : ℚ), (-19 / 20000 : ℚ), (1 / 4000 : ℚ), (-63 / 1000000 : ℚ), (1 / 62500 : ℚ), (-1 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_2_12 (z : ℝ) : A48 z 2 12 = (-8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 2 12 = (-8809 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_2_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 2 12 = (-7391 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 2 12 = (3223 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 2 12 = (-19 / 20000 : ℝ) := by
    rw [Cj_cast, pairC_2_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 2 12 = (1 / 4000 : ℝ) := by
    rw [Cj_cast, pairC_2_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 2 12 = (-63 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 2 12 = (1 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_2_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 2 12 = (-1 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_2_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_2_19 (l : Fin 8) : Cq l 2 19 = ([(-4141 / 500000 : ℚ), (-3469 / 1000000 : ℚ), (303 / 200000 : ℚ), (-7 / 15625 : ℚ), (59 / 500000 : ℚ), (-3 / 100000 : ℚ), (7 / 1000000 : ℚ), (-1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_2_19 (z : ℝ) : A48 z 2 19 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 2 19 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_2_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 2 19 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 2 19 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_2_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 2 19 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_2_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 2 19 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_2_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 2 19 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_2_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 2 19 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 2 19 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_2_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_2_25 (l : Fin 8) : Cq l 2 25 = ([(-3493 / 1000000 : ℚ), (-19 / 15625 : ℚ), (541 / 1000000 : ℚ), (-79 / 500000 : ℚ), (41 / 1000000 : ℚ), (-1 / 100000 : ℚ), (3 / 1000000 : ℚ), (-1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_2_25 (z : ℝ) : A48 z 2 25 = (-3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 2 25 = (-3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 2 25 = (-19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_2_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 2 25 = (541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 2 25 = (-79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_2_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 2 25 = (41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 2 25 = (-1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_2_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 2 25 = (3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 2 25 = (-1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_2_29 (l : Fin 8) : Cq l 2 29 = ([(-3493 / 1000000 : ℚ), (-19 / 15625 : ℚ), (541 / 1000000 : ℚ), (-79 / 500000 : ℚ), (41 / 1000000 : ℚ), (-1 / 100000 : ℚ), (3 / 1000000 : ℚ), (-1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_2_29 (z : ℝ) : A48 z 2 29 = (-3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 2 29 = (-3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 2 29 = (-19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_2_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 2 29 = (541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 2 29 = (-79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_2_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 2 29 = (41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 2 29 = (-1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_2_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 2 29 = (3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 2 29 = (-1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_2_39 (l : Fin 8) : Cq l 2 39 = ([(-8809 / 500000 : ℚ), (-7391 / 1000000 : ℚ), (3223 / 1000000 : ℚ), (-19 / 20000 : ℚ), (1 / 4000 : ℚ), (-63 / 1000000 : ℚ), (1 / 62500 : ℚ), (-1 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_2_39 (z : ℝ) : A48 z 2 39 = (-8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 2 39 = (-8809 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_2_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 2 39 = (-7391 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 2 39 = (3223 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 2 39 = (-19 / 20000 : ℝ) := by
    rw [Cj_cast, pairC_2_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 2 39 = (1 / 4000 : ℝ) := by
    rw [Cj_cast, pairC_2_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 2 39 = (-63 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 2 39 = (1 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_2_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 2 39 = (-1 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_2_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_2_44 (l : Fin 8) : Cq l 2 44 = ([(-4141 / 500000 : ℚ), (-3469 / 1000000 : ℚ), (303 / 200000 : ℚ), (-7 / 15625 : ℚ), (59 / 500000 : ℚ), (-3 / 100000 : ℚ), (7 / 1000000 : ℚ), (-1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_2_44 (z : ℝ) : A48 z 2 44 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 2 44 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_2_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 2 44 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 2 44 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_2_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 2 44 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_2_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 2 44 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_2_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 2 44 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_2_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 2 44 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_2_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 2 44 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_2_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_4_4 (l : Fin 8) : Cq l 4 4 = ([(3493 / 1000000 : ℚ), (19 / 15625 : ℚ), (-541 / 1000000 : ℚ), (79 / 500000 : ℚ), (-41 / 1000000 : ℚ), (1 / 100000 : ℚ), (-3 / 1000000 : ℚ), (1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_4_4 (z : ℝ) : A48 z 4 4 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 4 4 = (3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 4 4 = (19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_4_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 4 4 = (-541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 4 4 = (79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_4_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 4 4 = (-41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 4 4 = (1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_4_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 4 4 = (-3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 4 4 = (1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_4_11 (l : Fin 8) : Cq l 4 11 = ([(4141 / 500000 : ℚ), (3469 / 1000000 : ℚ), (-303 / 200000 : ℚ), (7 / 15625 : ℚ), (-59 / 500000 : ℚ), (3 / 100000 : ℚ), (-7 / 1000000 : ℚ), (1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_4_11 (z : ℝ) : A48 z 4 11 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 4 11 = (4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_4_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 4 11 = (3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 4 11 = (-303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_4_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 4 11 = (7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_4_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 4 11 = (-59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_4_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 4 11 = (3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_4_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 4 11 = (-7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 4 11 = (1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_4_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_4_12 (l : Fin 8) : Cq l 4 12 = ([(8809 / 500000 : ℚ), (7391 / 1000000 : ℚ), (-3223 / 1000000 : ℚ), (19 / 20000 : ℚ), (-1 / 4000 : ℚ), (63 / 1000000 : ℚ), (-1 / 62500 : ℚ), (1 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_4_12 (z : ℝ) : A48 z 4 12 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 4 12 = (8809 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_4_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 4 12 = (7391 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 4 12 = (-3223 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 4 12 = (19 / 20000 : ℝ) := by
    rw [Cj_cast, pairC_4_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 4 12 = (-1 / 4000 : ℝ) := by
    rw [Cj_cast, pairC_4_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 4 12 = (63 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 4 12 = (-1 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_4_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 4 12 = (1 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_4_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_4_19 (l : Fin 8) : Cq l 4 19 = ([(4141 / 500000 : ℚ), (3469 / 1000000 : ℚ), (-303 / 200000 : ℚ), (7 / 15625 : ℚ), (-59 / 500000 : ℚ), (3 / 100000 : ℚ), (-7 / 1000000 : ℚ), (1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_4_19 (z : ℝ) : A48 z 4 19 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 4 19 = (4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_4_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 4 19 = (3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 4 19 = (-303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_4_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 4 19 = (7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_4_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 4 19 = (-59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_4_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 4 19 = (3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_4_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 4 19 = (-7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 4 19 = (1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_4_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_4_25 (l : Fin 8) : Cq l 4 25 = ([(3493 / 1000000 : ℚ), (19 / 15625 : ℚ), (-541 / 1000000 : ℚ), (79 / 500000 : ℚ), (-41 / 1000000 : ℚ), (1 / 100000 : ℚ), (-3 / 1000000 : ℚ), (1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_4_25 (z : ℝ) : A48 z 4 25 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 4 25 = (3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 4 25 = (19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_4_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 4 25 = (-541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 4 25 = (79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_4_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 4 25 = (-41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 4 25 = (1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_4_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 4 25 = (-3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 4 25 = (1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_4_29 (l : Fin 8) : Cq l 4 29 = ([(3493 / 1000000 : ℚ), (19 / 15625 : ℚ), (-541 / 1000000 : ℚ), (79 / 500000 : ℚ), (-41 / 1000000 : ℚ), (1 / 100000 : ℚ), (-3 / 1000000 : ℚ), (1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_4_29 (z : ℝ) : A48 z 4 29 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 4 29 = (3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 4 29 = (19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_4_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 4 29 = (-541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 4 29 = (79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_4_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 4 29 = (-41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 4 29 = (1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_4_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 4 29 = (-3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 4 29 = (1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_4_39 (l : Fin 8) : Cq l 4 39 = ([(8809 / 500000 : ℚ), (7391 / 1000000 : ℚ), (-3223 / 1000000 : ℚ), (19 / 20000 : ℚ), (-1 / 4000 : ℚ), (63 / 1000000 : ℚ), (-1 / 62500 : ℚ), (1 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_4_39 (z : ℝ) : A48 z 4 39 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 4 39 = (8809 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_4_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 4 39 = (7391 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 4 39 = (-3223 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 4 39 = (19 / 20000 : ℝ) := by
    rw [Cj_cast, pairC_4_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 4 39 = (-1 / 4000 : ℝ) := by
    rw [Cj_cast, pairC_4_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 4 39 = (63 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 4 39 = (-1 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_4_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 4 39 = (1 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_4_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_4_44 (l : Fin 8) : Cq l 4 44 = ([(4141 / 500000 : ℚ), (3469 / 1000000 : ℚ), (-303 / 200000 : ℚ), (7 / 15625 : ℚ), (-59 / 500000 : ℚ), (3 / 100000 : ℚ), (-7 / 1000000 : ℚ), (1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_4_44 (z : ℝ) : A48 z 4 44 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 4 44 = (4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_4_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 4 44 = (3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 4 44 = (-303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_4_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 4 44 = (7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_4_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 4 44 = (-59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_4_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 4 44 = (3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_4_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 4 44 = (-7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_4_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 4 44 = (1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_4_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_11_11 (l : Fin 8) : Cq l 11 11 = ([(4859 / 250000 : ℚ), (1243 / 125000 : ℚ), (-2141 / 500000 : ℚ), (319 / 250000 : ℚ), (-341 / 1000000 : ℚ), (87 / 1000000 : ℚ), (-11 / 500000 : ℚ), (3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_11_11 (z : ℝ) : A48 z 11 11 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 11 11 = (4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_11_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 11 11 = (1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_11_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 11 11 = (-2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 11 11 = (319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_11_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 11 11 = (-341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_11_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 11 11 = (87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_11_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 11 11 = (-11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 11 11 = (3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_11_12 (l : Fin 8) : Cq l 11 12 = ([(20653 / 500000 : ℚ), (21171 / 1000000 : ℚ), (-9099 / 1000000 : ℚ), (2707 / 1000000 : ℚ), (-361 / 500000 : ℚ), (37 / 200000 : ℚ), (-23 / 500000 : ℚ), (3 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_11_12 (z : ℝ) : A48 z 11 12 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 11 12 = (20653 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 11 12 = (21171 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_11_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 11 12 = (-9099 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_11_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 11 12 = (2707 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_11_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 11 12 = (-361 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 11 12 = (37 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_11_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 11 12 = (-23 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 11 12 = (3 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_11_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_11_19 (l : Fin 8) : Cq l 11 19 = ([(4859 / 250000 : ℚ), (1243 / 125000 : ℚ), (-2141 / 500000 : ℚ), (319 / 250000 : ℚ), (-341 / 1000000 : ℚ), (87 / 1000000 : ℚ), (-11 / 500000 : ℚ), (3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_11_19 (z : ℝ) : A48 z 11 19 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 11 19 = (4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_11_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 11 19 = (1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_11_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 11 19 = (-2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 11 19 = (319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_11_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 11 19 = (-341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_11_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 11 19 = (87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_11_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 11 19 = (-11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 11 19 = (3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_11_25 (l : Fin 8) : Cq l 11 25 = ([(4141 / 500000 : ℚ), (3469 / 1000000 : ℚ), (-303 / 200000 : ℚ), (7 / 15625 : ℚ), (-59 / 500000 : ℚ), (3 / 100000 : ℚ), (-7 / 1000000 : ℚ), (1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_11_25 (z : ℝ) : A48 z 11 25 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 11 25 = (4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 11 25 = (3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_11_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 11 25 = (-303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_11_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 11 25 = (7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_11_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 11 25 = (-59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 11 25 = (3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_11_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 11 25 = (-7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_11_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 11 25 = (1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_11_29 (l : Fin 8) : Cq l 11 29 = ([(4141 / 500000 : ℚ), (3469 / 1000000 : ℚ), (-303 / 200000 : ℚ), (7 / 15625 : ℚ), (-59 / 500000 : ℚ), (3 / 100000 : ℚ), (-7 / 1000000 : ℚ), (1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_11_29 (z : ℝ) : A48 z 11 29 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 11 29 = (4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 11 29 = (3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_11_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 11 29 = (-303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_11_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 11 29 = (7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_11_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 11 29 = (-59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 11 29 = (3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_11_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 11 29 = (-7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_11_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 11 29 = (1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_11_39 (l : Fin 8) : Cq l 11 39 = ([(20653 / 500000 : ℚ), (21171 / 1000000 : ℚ), (-9099 / 1000000 : ℚ), (2707 / 1000000 : ℚ), (-361 / 500000 : ℚ), (37 / 200000 : ℚ), (-23 / 500000 : ℚ), (3 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_11_39 (z : ℝ) : A48 z 11 39 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 11 39 = (20653 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 11 39 = (21171 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_11_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 11 39 = (-9099 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_11_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 11 39 = (2707 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_11_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 11 39 = (-361 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 11 39 = (37 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_11_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 11 39 = (-23 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 11 39 = (3 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_11_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_11_44 (l : Fin 8) : Cq l 11 44 = ([(4859 / 250000 : ℚ), (1243 / 125000 : ℚ), (-2141 / 500000 : ℚ), (319 / 250000 : ℚ), (-341 / 1000000 : ℚ), (87 / 1000000 : ℚ), (-11 / 500000 : ℚ), (3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_11_44 (z : ℝ) : A48 z 11 44 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 11 44 = (4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_11_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 11 44 = (1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_11_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 11 44 = (-2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 11 44 = (319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_11_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 11 44 = (-341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_11_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 11 44 = (87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_11_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 11 44 = (-11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 11 44 = (3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_11_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_12_12 (l : Fin 8) : Cq l 12 12 = ([(5487 / 62500 : ℚ), (1803 / 40000 : ℚ), (-19337 / 1000000 : ℚ), (359 / 62500 : ℚ), (-1529 / 1000000 : ℚ), (39 / 100000 : ℚ), (-49 / 500000 : ℚ), (3 / 125000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_12_12 (z : ℝ) : A48 z 12 12 = (5487 / 62500 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1803 / 40000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-19337 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (359 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1529 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (39 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-49 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 125000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 12 12 = (5487 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_12_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 12 12 = (1803 / 40000 : ℝ) := by
    rw [Cj_cast, pairC_12_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 12 12 = (-19337 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_12_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 12 12 = (359 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_12_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 12 12 = (-1529 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_12_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 12 12 = (39 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_12_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 12 12 = (-49 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_12_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 12 12 = (3 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_12_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_12_19 (l : Fin 8) : Cq l 12 19 = ([(20653 / 500000 : ℚ), (21171 / 1000000 : ℚ), (-9099 / 1000000 : ℚ), (2707 / 1000000 : ℚ), (-361 / 500000 : ℚ), (37 / 200000 : ℚ), (-23 / 500000 : ℚ), (3 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_12_19 (z : ℝ) : A48 z 12 19 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 12 19 = (20653 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_12_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 12 19 = (21171 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_12_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 12 19 = (-9099 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_12_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 12 19 = (2707 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_12_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 12 19 = (-361 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_12_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 12 19 = (37 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_12_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 12 19 = (-23 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_12_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 12 19 = (3 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_12_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_12_25 (l : Fin 8) : Cq l 12 25 = ([(8809 / 500000 : ℚ), (7391 / 1000000 : ℚ), (-3223 / 1000000 : ℚ), (19 / 20000 : ℚ), (-1 / 4000 : ℚ), (63 / 1000000 : ℚ), (-1 / 62500 : ℚ), (1 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_12_25 (z : ℝ) : A48 z 12 25 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 12 25 = (8809 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_12_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 12 25 = (7391 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_12_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 12 25 = (-3223 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_12_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 12 25 = (19 / 20000 : ℝ) := by
    rw [Cj_cast, pairC_12_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 12 25 = (-1 / 4000 : ℝ) := by
    rw [Cj_cast, pairC_12_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 12 25 = (63 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_12_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 12 25 = (-1 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_12_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 12 25 = (1 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_12_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_12_29 (l : Fin 8) : Cq l 12 29 = ([(8809 / 500000 : ℚ), (7391 / 1000000 : ℚ), (-3223 / 1000000 : ℚ), (19 / 20000 : ℚ), (-1 / 4000 : ℚ), (63 / 1000000 : ℚ), (-1 / 62500 : ℚ), (1 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_12_29 (z : ℝ) : A48 z 12 29 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 12 29 = (8809 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_12_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 12 29 = (7391 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_12_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 12 29 = (-3223 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_12_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 12 29 = (19 / 20000 : ℝ) := by
    rw [Cj_cast, pairC_12_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 12 29 = (-1 / 4000 : ℝ) := by
    rw [Cj_cast, pairC_12_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 12 29 = (63 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_12_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 12 29 = (-1 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_12_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 12 29 = (1 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_12_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_12_39 (l : Fin 8) : Cq l 12 39 = ([(5487 / 62500 : ℚ), (1803 / 40000 : ℚ), (-19337 / 1000000 : ℚ), (359 / 62500 : ℚ), (-1529 / 1000000 : ℚ), (39 / 100000 : ℚ), (-49 / 500000 : ℚ), (3 / 125000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_12_39 (z : ℝ) : A48 z 12 39 = (5487 / 62500 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1803 / 40000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-19337 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (359 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1529 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (39 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-49 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 125000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 12 39 = (5487 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_12_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 12 39 = (1803 / 40000 : ℝ) := by
    rw [Cj_cast, pairC_12_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 12 39 = (-19337 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_12_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 12 39 = (359 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_12_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 12 39 = (-1529 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_12_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 12 39 = (39 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_12_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 12 39 = (-49 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_12_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 12 39 = (3 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_12_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_12_44 (l : Fin 8) : Cq l 12 44 = ([(20653 / 500000 : ℚ), (21171 / 1000000 : ℚ), (-9099 / 1000000 : ℚ), (2707 / 1000000 : ℚ), (-361 / 500000 : ℚ), (37 / 200000 : ℚ), (-23 / 500000 : ℚ), (3 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_12_44 (z : ℝ) : A48 z 12 44 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 12 44 = (20653 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_12_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 12 44 = (21171 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_12_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 12 44 = (-9099 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_12_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 12 44 = (2707 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_12_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 12 44 = (-361 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_12_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 12 44 = (37 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_12_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 12 44 = (-23 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_12_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 12 44 = (3 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_12_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_19_19 (l : Fin 8) : Cq l 19 19 = ([(4859 / 250000 : ℚ), (1243 / 125000 : ℚ), (-2141 / 500000 : ℚ), (319 / 250000 : ℚ), (-341 / 1000000 : ℚ), (87 / 1000000 : ℚ), (-11 / 500000 : ℚ), (3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_19_19 (z : ℝ) : A48 z 19 19 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 19 19 = (4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_19_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 19 19 = (1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_19_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 19 19 = (-2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_19_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 19 19 = (319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_19_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 19 19 = (-341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_19_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 19 19 = (87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_19_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 19 19 = (-11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_19_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 19 19 = (3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_19_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_19_25 (l : Fin 8) : Cq l 19 25 = ([(4141 / 500000 : ℚ), (3469 / 1000000 : ℚ), (-303 / 200000 : ℚ), (7 / 15625 : ℚ), (-59 / 500000 : ℚ), (3 / 100000 : ℚ), (-7 / 1000000 : ℚ), (1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_19_25 (z : ℝ) : A48 z 19 25 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 19 25 = (4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_19_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 19 25 = (3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_19_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 19 25 = (-303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_19_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 19 25 = (7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_19_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 19 25 = (-59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_19_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 19 25 = (3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_19_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 19 25 = (-7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_19_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 19 25 = (1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_19_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_19_29 (l : Fin 8) : Cq l 19 29 = ([(4141 / 500000 : ℚ), (3469 / 1000000 : ℚ), (-303 / 200000 : ℚ), (7 / 15625 : ℚ), (-59 / 500000 : ℚ), (3 / 100000 : ℚ), (-7 / 1000000 : ℚ), (1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_19_29 (z : ℝ) : A48 z 19 29 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 19 29 = (4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_19_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 19 29 = (3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_19_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 19 29 = (-303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_19_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 19 29 = (7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_19_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 19 29 = (-59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_19_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 19 29 = (3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_19_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 19 29 = (-7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_19_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 19 29 = (1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_19_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_19_39 (l : Fin 8) : Cq l 19 39 = ([(20653 / 500000 : ℚ), (21171 / 1000000 : ℚ), (-9099 / 1000000 : ℚ), (2707 / 1000000 : ℚ), (-361 / 500000 : ℚ), (37 / 200000 : ℚ), (-23 / 500000 : ℚ), (3 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_19_39 (z : ℝ) : A48 z 19 39 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 19 39 = (20653 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_19_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 19 39 = (21171 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_19_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 19 39 = (-9099 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_19_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 19 39 = (2707 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_19_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 19 39 = (-361 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_19_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 19 39 = (37 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_19_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 19 39 = (-23 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_19_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 19 39 = (3 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_19_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_19_44 (l : Fin 8) : Cq l 19 44 = ([(4859 / 250000 : ℚ), (1243 / 125000 : ℚ), (-2141 / 500000 : ℚ), (319 / 250000 : ℚ), (-341 / 1000000 : ℚ), (87 / 1000000 : ℚ), (-11 / 500000 : ℚ), (3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_19_44 (z : ℝ) : A48 z 19 44 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 19 44 = (4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_19_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 19 44 = (1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_19_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 19 44 = (-2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_19_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 19 44 = (319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_19_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 19 44 = (-341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_19_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 19 44 = (87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_19_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 19 44 = (-11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_19_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 19 44 = (3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_19_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_25_25 (l : Fin 8) : Cq l 25 25 = ([(3493 / 1000000 : ℚ), (19 / 15625 : ℚ), (-541 / 1000000 : ℚ), (79 / 500000 : ℚ), (-41 / 1000000 : ℚ), (1 / 100000 : ℚ), (-3 / 1000000 : ℚ), (1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_25_25 (z : ℝ) : A48 z 25 25 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 25 25 = (3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_25_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 25 25 = (19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_25_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 25 25 = (-541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_25_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 25 25 = (79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_25_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 25 25 = (-41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_25_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 25 25 = (1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_25_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 25 25 = (-3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_25_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 25 25 = (1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_25_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_25_29 (l : Fin 8) : Cq l 25 29 = ([(3493 / 1000000 : ℚ), (19 / 15625 : ℚ), (-541 / 1000000 : ℚ), (79 / 500000 : ℚ), (-41 / 1000000 : ℚ), (1 / 100000 : ℚ), (-3 / 1000000 : ℚ), (1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_25_29 (z : ℝ) : A48 z 25 29 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 25 29 = (3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_25_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 25 29 = (19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_25_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 25 29 = (-541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_25_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 25 29 = (79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_25_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 25 29 = (-41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_25_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 25 29 = (1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_25_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 25 29 = (-3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_25_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 25 29 = (1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_25_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_25_39 (l : Fin 8) : Cq l 25 39 = ([(8809 / 500000 : ℚ), (7391 / 1000000 : ℚ), (-3223 / 1000000 : ℚ), (19 / 20000 : ℚ), (-1 / 4000 : ℚ), (63 / 1000000 : ℚ), (-1 / 62500 : ℚ), (1 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_25_39 (z : ℝ) : A48 z 25 39 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 25 39 = (8809 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_25_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 25 39 = (7391 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_25_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 25 39 = (-3223 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_25_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 25 39 = (19 / 20000 : ℝ) := by
    rw [Cj_cast, pairC_25_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 25 39 = (-1 / 4000 : ℝ) := by
    rw [Cj_cast, pairC_25_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 25 39 = (63 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_25_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 25 39 = (-1 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_25_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 25 39 = (1 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_25_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_25_44 (l : Fin 8) : Cq l 25 44 = ([(4141 / 500000 : ℚ), (3469 / 1000000 : ℚ), (-303 / 200000 : ℚ), (7 / 15625 : ℚ), (-59 / 500000 : ℚ), (3 / 100000 : ℚ), (-7 / 1000000 : ℚ), (1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_25_44 (z : ℝ) : A48 z 25 44 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 25 44 = (4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_25_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 25 44 = (3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_25_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 25 44 = (-303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_25_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 25 44 = (7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_25_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 25 44 = (-59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_25_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 25 44 = (3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_25_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 25 44 = (-7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_25_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 25 44 = (1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_25_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_29_29 (l : Fin 8) : Cq l 29 29 = ([(3493 / 1000000 : ℚ), (19 / 15625 : ℚ), (-541 / 1000000 : ℚ), (79 / 500000 : ℚ), (-41 / 1000000 : ℚ), (1 / 100000 : ℚ), (-3 / 1000000 : ℚ), (1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_29_29 (z : ℝ) : A48 z 29 29 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 29 29 = (3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_29_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 29 29 = (19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_29_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 29 29 = (-541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_29_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 29 29 = (79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_29_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 29 29 = (-41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_29_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 29 29 = (1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_29_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 29 29 = (-3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_29_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 29 29 = (1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_29_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_29_39 (l : Fin 8) : Cq l 29 39 = ([(8809 / 500000 : ℚ), (7391 / 1000000 : ℚ), (-3223 / 1000000 : ℚ), (19 / 20000 : ℚ), (-1 / 4000 : ℚ), (63 / 1000000 : ℚ), (-1 / 62500 : ℚ), (1 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_29_39 (z : ℝ) : A48 z 29 39 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 29 39 = (8809 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_29_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 29 39 = (7391 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_29_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 29 39 = (-3223 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_29_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 29 39 = (19 / 20000 : ℝ) := by
    rw [Cj_cast, pairC_29_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 29 39 = (-1 / 4000 : ℝ) := by
    rw [Cj_cast, pairC_29_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 29 39 = (63 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_29_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 29 39 = (-1 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_29_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 29 39 = (1 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_29_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_29_44 (l : Fin 8) : Cq l 29 44 = ([(4141 / 500000 : ℚ), (3469 / 1000000 : ℚ), (-303 / 200000 : ℚ), (7 / 15625 : ℚ), (-59 / 500000 : ℚ), (3 / 100000 : ℚ), (-7 / 1000000 : ℚ), (1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_29_44 (z : ℝ) : A48 z 29 44 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 29 44 = (4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_29_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 29 44 = (3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_29_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 29 44 = (-303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_29_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 29 44 = (7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_29_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 29 44 = (-59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_29_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 29 44 = (3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_29_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 29 44 = (-7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_29_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 29 44 = (1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_29_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_34_2 (l : Fin 8) : Cq l 34 2 = ([(4141 / 500000 : ℚ), (3469 / 1000000 : ℚ), (-303 / 200000 : ℚ), (7 / 15625 : ℚ), (-59 / 500000 : ℚ), (3 / 100000 : ℚ), (-7 / 1000000 : ℚ), (1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_34_2 (z : ℝ) : A48 z 34 2 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 34 2 = (4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 2 = (3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 2 = (-303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_34_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 2 = (7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_34_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 2 = (-59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 2 = (3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_34_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 2 = (-7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 2 = (1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_34_4 (l : Fin 8) : Cq l 34 4 = ([(-4141 / 500000 : ℚ), (-3469 / 1000000 : ℚ), (303 / 200000 : ℚ), (-7 / 15625 : ℚ), (59 / 500000 : ℚ), (-3 / 100000 : ℚ), (7 / 1000000 : ℚ), (-1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_34_4 (z : ℝ) : A48 z 34 4 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 34 4 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 4 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 4 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_34_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 4 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_34_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 4 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 4 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_34_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 4 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 4 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_34_11 (l : Fin 8) : Cq l 34 11 = ([(-4859 / 250000 : ℚ), (-1243 / 125000 : ℚ), (2141 / 500000 : ℚ), (-319 / 250000 : ℚ), (341 / 1000000 : ℚ), (-87 / 1000000 : ℚ), (11 / 500000 : ℚ), (-3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_34_11 (z : ℝ) : A48 z 34 11 = (-4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 34 11 = (-4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 11 = (-1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_34_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 11 = (2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 11 = (-319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 11 = (341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 11 = (-87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 11 = (11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 11 = (-3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_34_12 (l : Fin 8) : Cq l 34 12 = ([(-20653 / 500000 : ℚ), (-21171 / 1000000 : ℚ), (9099 / 1000000 : ℚ), (-2707 / 1000000 : ℚ), (361 / 500000 : ℚ), (-37 / 200000 : ℚ), (23 / 500000 : ℚ), (-3 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_34_12 (z : ℝ) : A48 z 34 12 = (-20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 34 12 = (-20653 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 12 = (-21171 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 12 = (9099 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 12 = (-2707 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 12 = (361 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 12 = (-37 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_34_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 12 = (23 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 12 = (-3 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_34_19 (l : Fin 8) : Cq l 34 19 = ([(-4859 / 250000 : ℚ), (-1243 / 125000 : ℚ), (2141 / 500000 : ℚ), (-319 / 250000 : ℚ), (341 / 1000000 : ℚ), (-87 / 1000000 : ℚ), (11 / 500000 : ℚ), (-3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_34_19 (z : ℝ) : A48 z 34 19 = (-4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 34 19 = (-4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 19 = (-1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_34_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 19 = (2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 19 = (-319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 19 = (341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 19 = (-87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 19 = (11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 19 = (-3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_34_25 (l : Fin 8) : Cq l 34 25 = ([(-4141 / 500000 : ℚ), (-3469 / 1000000 : ℚ), (303 / 200000 : ℚ), (-7 / 15625 : ℚ), (59 / 500000 : ℚ), (-3 / 100000 : ℚ), (7 / 1000000 : ℚ), (-1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_34_25 (z : ℝ) : A48 z 34 25 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 34 25 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 25 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 25 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_34_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 25 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_34_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 25 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 25 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_34_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 25 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 25 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_34_29 (l : Fin 8) : Cq l 34 29 = ([(-4141 / 500000 : ℚ), (-3469 / 1000000 : ℚ), (303 / 200000 : ℚ), (-7 / 15625 : ℚ), (59 / 500000 : ℚ), (-3 / 100000 : ℚ), (7 / 1000000 : ℚ), (-1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_34_29 (z : ℝ) : A48 z 34 29 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 34 29 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 29 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 29 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_34_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 29 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_34_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 29 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 29 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_34_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 29 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 29 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_34_34 (l : Fin 8) : Cq l 34 34 = ([(4859 / 250000 : ℚ), (1243 / 125000 : ℚ), (-2141 / 500000 : ℚ), (319 / 250000 : ℚ), (-341 / 1000000 : ℚ), (87 / 1000000 : ℚ), (-11 / 500000 : ℚ), (3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_34_34 (z : ℝ) : A48 z 34 34 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 34 34 = (4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_34]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 34 = (1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_34_34]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 34 = (-2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_34]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 34 = (319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_34]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 34 = (-341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_34]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 34 = (87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_34]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 34 = (-11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_34]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 34 = (3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_34]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_34_39 (l : Fin 8) : Cq l 34 39 = ([(-20653 / 500000 : ℚ), (-21171 / 1000000 : ℚ), (9099 / 1000000 : ℚ), (-2707 / 1000000 : ℚ), (361 / 500000 : ℚ), (-37 / 200000 : ℚ), (23 / 500000 : ℚ), (-3 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_34_39 (z : ℝ) : A48 z 34 39 = (-20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 34 39 = (-20653 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 39 = (-21171 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 39 = (9099 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 39 = (-2707 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 39 = (361 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 39 = (-37 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_34_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 39 = (23 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 39 = (-3 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_34_44 (l : Fin 8) : Cq l 34 44 = ([(-4859 / 250000 : ℚ), (-1243 / 125000 : ℚ), (2141 / 500000 : ℚ), (-319 / 250000 : ℚ), (341 / 1000000 : ℚ), (-87 / 1000000 : ℚ), (11 / 500000 : ℚ), (-3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_34_44 (z : ℝ) : A48 z 34 44 = (-4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 34 44 = (-4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 44 = (-1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_34_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 44 = (2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 44 = (-319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 44 = (341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 44 = (-87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 44 = (11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 44 = (-3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_39_39 (l : Fin 8) : Cq l 39 39 = ([(5487 / 62500 : ℚ), (1803 / 40000 : ℚ), (-19337 / 1000000 : ℚ), (359 / 62500 : ℚ), (-1529 / 1000000 : ℚ), (39 / 100000 : ℚ), (-49 / 500000 : ℚ), (3 / 125000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_39_39 (z : ℝ) : A48 z 39 39 = (5487 / 62500 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1803 / 40000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-19337 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (359 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1529 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (39 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-49 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 125000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 39 39 = (5487 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_39_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 39 39 = (1803 / 40000 : ℝ) := by
    rw [Cj_cast, pairC_39_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 39 39 = (-19337 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_39_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 39 39 = (359 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_39_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 39 39 = (-1529 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_39_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 39 39 = (39 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_39_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 39 39 = (-49 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_39_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 39 39 = (3 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_39_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_39_44 (l : Fin 8) : Cq l 39 44 = ([(20653 / 500000 : ℚ), (21171 / 1000000 : ℚ), (-9099 / 1000000 : ℚ), (2707 / 1000000 : ℚ), (-361 / 500000 : ℚ), (37 / 200000 : ℚ), (-23 / 500000 : ℚ), (3 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_39_44 (z : ℝ) : A48 z 39 44 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 39 44 = (20653 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_39_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 39 44 = (21171 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_39_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 39 44 = (-9099 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_39_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 39 44 = (2707 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_39_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 39 44 = (-361 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_39_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 39 44 = (37 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_39_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 39 44 = (-23 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_39_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 39 44 = (3 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_39_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_44_44 (l : Fin 8) : Cq l 44 44 = ([(4859 / 250000 : ℚ), (1243 / 125000 : ℚ), (-2141 / 500000 : ℚ), (319 / 250000 : ℚ), (-341 / 1000000 : ℚ), (87 / 1000000 : ℚ), (-11 / 500000 : ℚ), (3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_44_44 (z : ℝ) : A48 z 44 44 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 44 44 = (4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_44_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 44 44 = (1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_44_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 44 44 = (-2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_44_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 44 44 = (319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_44_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 44 44 = (-341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_44_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 44 44 = (87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_44_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 44 44 = (-11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_44_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 44 44 = (3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_44_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairA_2_34 (z : ℝ) : A48 z 2 34 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 2 34]
  exact pairA_34_2 z

theorem pairA_4_2 (z : ℝ) : A48 z 4 2 = (-3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 4 2]
  exact pairA_2_4 z

theorem pairA_4_34 (z : ℝ) : A48 z 4 34 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 4 34]
  exact pairA_34_4 z

theorem pairA_11_2 (z : ℝ) : A48 z 11 2 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 11 2]
  exact pairA_2_11 z

theorem pairA_11_4 (z : ℝ) : A48 z 11 4 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 11 4]
  exact pairA_4_11 z

theorem pairA_11_34 (z : ℝ) : A48 z 11 34 = (-4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 11 34]
  exact pairA_34_11 z

theorem pairA_12_2 (z : ℝ) : A48 z 12 2 = (-8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 12 2]
  exact pairA_2_12 z

theorem pairA_12_4 (z : ℝ) : A48 z 12 4 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 12 4]
  exact pairA_4_12 z

theorem pairA_12_11 (z : ℝ) : A48 z 12 11 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 12 11]
  exact pairA_11_12 z

theorem pairA_12_34 (z : ℝ) : A48 z 12 34 = (-20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 12 34]
  exact pairA_34_12 z

theorem pairA_19_2 (z : ℝ) : A48 z 19 2 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 19 2]
  exact pairA_2_19 z

theorem pairA_19_4 (z : ℝ) : A48 z 19 4 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 19 4]
  exact pairA_4_19 z

theorem pairA_19_11 (z : ℝ) : A48 z 19 11 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 19 11]
  exact pairA_11_19 z

theorem pairA_19_12 (z : ℝ) : A48 z 19 12 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 19 12]
  exact pairA_12_19 z

theorem pairA_19_34 (z : ℝ) : A48 z 19 34 = (-4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 19 34]
  exact pairA_34_19 z

theorem pairA_25_2 (z : ℝ) : A48 z 25 2 = (-3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 25 2]
  exact pairA_2_25 z

theorem pairA_25_4 (z : ℝ) : A48 z 25 4 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 25 4]
  exact pairA_4_25 z

theorem pairA_25_11 (z : ℝ) : A48 z 25 11 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 25 11]
  exact pairA_11_25 z

theorem pairA_25_12 (z : ℝ) : A48 z 25 12 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 25 12]
  exact pairA_12_25 z

theorem pairA_25_19 (z : ℝ) : A48 z 25 19 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 25 19]
  exact pairA_19_25 z

theorem pairA_25_34 (z : ℝ) : A48 z 25 34 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 25 34]
  exact pairA_34_25 z

theorem pairA_29_2 (z : ℝ) : A48 z 29 2 = (-3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 29 2]
  exact pairA_2_29 z

theorem pairA_29_4 (z : ℝ) : A48 z 29 4 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 29 4]
  exact pairA_4_29 z

theorem pairA_29_11 (z : ℝ) : A48 z 29 11 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 29 11]
  exact pairA_11_29 z

theorem pairA_29_12 (z : ℝ) : A48 z 29 12 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 29 12]
  exact pairA_12_29 z

theorem pairA_29_19 (z : ℝ) : A48 z 29 19 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 29 19]
  exact pairA_19_29 z

theorem pairA_29_25 (z : ℝ) : A48 z 29 25 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 29 25]
  exact pairA_25_29 z

theorem pairA_29_34 (z : ℝ) : A48 z 29 34 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 29 34]
  exact pairA_34_29 z

theorem pairA_39_2 (z : ℝ) : A48 z 39 2 = (-8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 39 2]
  exact pairA_2_39 z

theorem pairA_39_4 (z : ℝ) : A48 z 39 4 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 39 4]
  exact pairA_4_39 z

theorem pairA_39_11 (z : ℝ) : A48 z 39 11 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 39 11]
  exact pairA_11_39 z

theorem pairA_39_12 (z : ℝ) : A48 z 39 12 = (5487 / 62500 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1803 / 40000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-19337 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (359 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1529 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (39 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-49 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 125000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 39 12]
  exact pairA_12_39 z

theorem pairA_39_19 (z : ℝ) : A48 z 39 19 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 39 19]
  exact pairA_19_39 z

theorem pairA_39_25 (z : ℝ) : A48 z 39 25 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 39 25]
  exact pairA_25_39 z

theorem pairA_39_29 (z : ℝ) : A48 z 39 29 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 39 29]
  exact pairA_29_39 z

theorem pairA_39_34 (z : ℝ) : A48 z 39 34 = (-20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 39 34]
  exact pairA_34_39 z

theorem pairA_44_2 (z : ℝ) : A48 z 44 2 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 44 2]
  exact pairA_2_44 z

theorem pairA_44_4 (z : ℝ) : A48 z 44 4 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 44 4]
  exact pairA_4_44 z

theorem pairA_44_11 (z : ℝ) : A48 z 44 11 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 44 11]
  exact pairA_11_44 z

theorem pairA_44_12 (z : ℝ) : A48 z 44 12 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 44 12]
  exact pairA_12_44 z

theorem pairA_44_19 (z : ℝ) : A48 z 44 19 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 44 19]
  exact pairA_19_44 z

theorem pairA_44_25 (z : ℝ) : A48 z 44 25 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 44 25]
  exact pairA_25_44 z

theorem pairA_44_29 (z : ℝ) : A48 z 44 29 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 44 29]
  exact pairA_29_44 z

theorem pairA_44_34 (z : ℝ) : A48 z 44 34 = (-4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 44 34]
  exact pairA_34_44 z

theorem pairA_44_39 (z : ℝ) : A48 z 44 39 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 44 39]
  exact pairA_39_44 z

theorem pairB_34_2 (z : ℝ) : B48 z 34 2 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (3469 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-303 / 50000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (42 / 15625 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-59 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (3 / 10000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-21 / 250000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 250000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
  have h0 : Cj 0 34 2 = (4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 2 = (3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 2 = (-303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_34_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 2 = (7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_34_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 2 = (-59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 2 = (3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_34_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 2 = (-7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 2 = (1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_2]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairB_34_4 (z : ℝ) : B48 z 34 4 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (-3469 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (303 / 50000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-42 / 15625 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (59 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-3 / 10000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (21 / 250000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 250000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
  have h0 : Cj 0 34 4 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 4 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 4 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_34_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 4 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_34_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 4 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 4 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_34_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 4 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 4 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_4]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairB_34_11 (z : ℝ) : B48 z 34 11 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (-1243 / 62500 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (2141 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-957 / 125000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (341 / 125000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-87 / 100000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (33 / 125000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-21 / 250000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
  have h0 : Cj 0 34 11 = (-4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 11 = (-1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_34_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 11 = (2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 11 = (-319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 11 = (341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 11 = (-87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 11 = (11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 11 = (-3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_11]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairB_34_12 (z : ℝ) : B48 z 34 12 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (-21171 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (9099 / 250000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-8121 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (361 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-37 / 20000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (69 / 125000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-21 / 125000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
  have h0 : Cj 0 34 12 = (-20653 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 12 = (-21171 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 12 = (9099 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 12 = (-2707 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 12 = (361 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 12 = (-37 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_34_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 12 = (23 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 12 = (-3 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_12]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairB_34_19 (z : ℝ) : B48 z 34 19 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (-1243 / 62500 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (2141 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-957 / 125000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (341 / 125000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-87 / 100000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (33 / 125000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-21 / 250000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
  have h0 : Cj 0 34 19 = (-4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 19 = (-1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_34_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 19 = (2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 19 = (-319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 19 = (341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 19 = (-87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 19 = (11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 19 = (-3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_19]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairB_34_25 (z : ℝ) : B48 z 34 25 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (-3469 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (303 / 50000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-42 / 15625 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (59 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-3 / 10000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (21 / 250000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 250000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
  have h0 : Cj 0 34 25 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 25 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 25 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_34_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 25 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_34_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 25 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 25 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_34_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 25 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 25 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_25]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairB_34_29 (z : ℝ) : B48 z 34 29 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (-3469 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (303 / 50000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-42 / 15625 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (59 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-3 / 10000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (21 / 250000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 250000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
  have h0 : Cj 0 34 29 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 29 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 29 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_34_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 29 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_34_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 29 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 29 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_34_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 29 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 29 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_29]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairB_34_34 (z : ℝ) : B48 z 34 34 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (1243 / 62500 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-2141 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (957 / 125000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-341 / 125000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (87 / 100000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-33 / 125000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (21 / 250000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
  have h0 : Cj 0 34 34 = (4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_34]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 34 = (1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_34_34]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 34 = (-2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_34]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 34 = (319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_34]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 34 = (-341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_34]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 34 = (87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_34]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 34 = (-11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_34]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 34 = (3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_34]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairB_34_39 (z : ℝ) : B48 z 34 39 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (-21171 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (9099 / 250000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-8121 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (361 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-37 / 20000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (69 / 125000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-21 / 125000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
  have h0 : Cj 0 34 39 = (-20653 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 39 = (-21171 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 39 = (9099 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 39 = (-2707 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 39 = (361 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 39 = (-37 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_34_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 39 = (23 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 39 = (-3 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_39]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairB_34_44 (z : ℝ) : B48 z 34 44 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (-1243 / 62500 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (2141 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-957 / 125000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (341 / 125000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-87 / 100000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (33 / 125000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-21 / 250000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
  have h0 : Cj 0 34 44 = (-4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 34 44 = (-1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_34_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 34 44 = (2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 34 44 = (-319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_34_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 34 44 = (341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 34 44 = (-87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_34_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 34 44 = (11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 34 44 = (-3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_34_44]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

end CPhysUnit557Dense10Polynomial656
