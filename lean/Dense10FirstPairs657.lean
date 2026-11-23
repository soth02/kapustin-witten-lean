import Dense10Correction656
set_option autoImplicit false
open KWCPhys363 CPhysUnit557Rows10_11Clearing272 CPhysUnit557ModeBlockCompression275
open scoped Matrix BigOperators
namespace CPhysUnit557Dense10Polynomial656

theorem pairC_1_1 (l : Fin 8) : Cq l 1 1 = ([(3493 / 1000000 : ℚ), (19 / 15625 : ℚ), (-541 / 1000000 : ℚ), (79 / 500000 : ℚ), (-41 / 1000000 : ℚ), (1 / 100000 : ℚ), (-3 / 1000000 : ℚ), (1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_1_1 (z : ℝ) : A48 z 1 1 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 1 1 = (3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_1_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 1 1 = (19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_1_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 1 1 = (-541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_1_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 1 1 = (79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_1_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 1 1 = (-41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_1_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 1 1 = (1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_1_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 1 1 = (-3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_1_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 1 1 = (1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_1_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_5_1 (l : Fin 8) : Cq l 5 1 = ([(3493 / 1000000 : ℚ), (19 / 15625 : ℚ), (-541 / 1000000 : ℚ), (79 / 500000 : ℚ), (-41 / 1000000 : ℚ), (1 / 100000 : ℚ), (-3 / 1000000 : ℚ), (1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_5_1 (z : ℝ) : A48 z 5 1 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 5 1 = (3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 5 1 = (19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_5_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 5 1 = (-541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 5 1 = (79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_5_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 5 1 = (-41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 5 1 = (1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_5_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 5 1 = (-3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 5 1 = (1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_10_1 (l : Fin 8) : Cq l 10 1 = ([(-4141 / 500000 : ℚ), (-3469 / 1000000 : ℚ), (303 / 200000 : ℚ), (-7 / 15625 : ℚ), (59 / 500000 : ℚ), (-3 / 100000 : ℚ), (7 / 1000000 : ℚ), (-1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_10_1 (z : ℝ) : A48 z 10 1 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 10 1 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 10 1 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 10 1 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_10_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 10 1 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_10_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 10 1 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 10 1 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_10_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 10 1 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 10 1 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_10_5 (l : Fin 8) : Cq l 10 5 = ([(-4141 / 500000 : ℚ), (-3469 / 1000000 : ℚ), (303 / 200000 : ℚ), (-7 / 15625 : ℚ), (59 / 500000 : ℚ), (-3 / 100000 : ℚ), (7 / 1000000 : ℚ), (-1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_10_5 (z : ℝ) : A48 z 10 5 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 10 5 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_5]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 10 5 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_5]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 10 5 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_10_5]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 10 5 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_10_5]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 10 5 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_5]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 10 5 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_10_5]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 10 5 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_5]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 10 5 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_5]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_10_10 (l : Fin 8) : Cq l 10 10 = ([(4859 / 250000 : ℚ), (1243 / 125000 : ℚ), (-2141 / 500000 : ℚ), (319 / 250000 : ℚ), (-341 / 1000000 : ℚ), (87 / 1000000 : ℚ), (-11 / 500000 : ℚ), (3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_10_10 (z : ℝ) : A48 z 10 10 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 10 10 = (4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_10_10]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 10 10 = (1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_10_10]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 10 10 = (-2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_10]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 10 10 = (319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_10_10]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 10 10 = (-341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_10]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 10 10 = (87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_10]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 10 10 = (-11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_10]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 10 10 = (3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_10]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_10_15 (l : Fin 8) : Cq l 10 15 = ([(-20653 / 500000 : ℚ), (-21171 / 1000000 : ℚ), (9099 / 1000000 : ℚ), (-2707 / 1000000 : ℚ), (361 / 500000 : ℚ), (-37 / 200000 : ℚ), (23 / 500000 : ℚ), (-3 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_10_15 (z : ℝ) : A48 z 10 15 = (-20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 10 15 = (-20653 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 10 15 = (-21171 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 10 15 = (9099 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 10 15 = (-2707 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 10 15 = (361 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 10 15 = (-37 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_10_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 10 15 = (23 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 10 15 = (-3 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_10_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_10_20 (l : Fin 8) : Cq l 10 20 = ([(-4859 / 250000 : ℚ), (-1243 / 125000 : ℚ), (2141 / 500000 : ℚ), (-319 / 250000 : ℚ), (341 / 1000000 : ℚ), (-87 / 1000000 : ℚ), (11 / 500000 : ℚ), (-3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_10_20 (z : ℝ) : A48 z 10 20 = (-4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 10 20 = (-4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_10_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 10 20 = (-1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_10_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 10 20 = (2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 10 20 = (-319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_10_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 10 20 = (341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 10 20 = (-87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 10 20 = (11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 10 20 = (-3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_10_26 (l : Fin 8) : Cq l 10 26 = ([(-4141 / 500000 : ℚ), (-3469 / 1000000 : ℚ), (303 / 200000 : ℚ), (-7 / 15625 : ℚ), (59 / 500000 : ℚ), (-3 / 100000 : ℚ), (7 / 1000000 : ℚ), (-1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_10_26 (z : ℝ) : A48 z 10 26 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 10 26 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 10 26 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 10 26 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_10_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 10 26 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_10_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 10 26 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 10 26 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_10_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 10 26 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 10 26 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_10_28 (l : Fin 8) : Cq l 10 28 = ([(4141 / 500000 : ℚ), (3469 / 1000000 : ℚ), (-303 / 200000 : ℚ), (7 / 15625 : ℚ), (-59 / 500000 : ℚ), (3 / 100000 : ℚ), (-7 / 1000000 : ℚ), (1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_10_28 (z : ℝ) : A48 z 10 28 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 10 28 = (4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 10 28 = (3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 10 28 = (-303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_10_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 10 28 = (7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_10_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 10 28 = (-59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 10 28 = (3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_10_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 10 28 = (-7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 10 28 = (1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_10_35 (l : Fin 8) : Cq l 10 35 = ([(4859 / 250000 : ℚ), (1243 / 125000 : ℚ), (-2141 / 500000 : ℚ), (319 / 250000 : ℚ), (-341 / 1000000 : ℚ), (87 / 1000000 : ℚ), (-11 / 500000 : ℚ), (3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_10_35 (z : ℝ) : A48 z 10 35 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 10 35 = (4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_10_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 10 35 = (1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_10_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 10 35 = (-2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 10 35 = (319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_10_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 10 35 = (-341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 10 35 = (87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 10 35 = (-11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 10 35 = (3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_10_36 (l : Fin 8) : Cq l 10 36 = ([(20653 / 500000 : ℚ), (21171 / 1000000 : ℚ), (-9099 / 1000000 : ℚ), (2707 / 1000000 : ℚ), (-361 / 500000 : ℚ), (37 / 200000 : ℚ), (-23 / 500000 : ℚ), (3 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_10_36 (z : ℝ) : A48 z 10 36 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 10 36 = (20653 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 10 36 = (21171 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 10 36 = (-9099 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 10 36 = (2707 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 10 36 = (-361 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 10 36 = (37 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_10_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 10 36 = (-23 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 10 36 = (3 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_10_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_10_43 (l : Fin 8) : Cq l 10 43 = ([(4859 / 250000 : ℚ), (1243 / 125000 : ℚ), (-2141 / 500000 : ℚ), (319 / 250000 : ℚ), (-341 / 1000000 : ℚ), (87 / 1000000 : ℚ), (-11 / 500000 : ℚ), (3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_10_43 (z : ℝ) : A48 z 10 43 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 10 43 = (4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_10_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 10 43 = (1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_10_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 10 43 = (-2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 10 43 = (319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_10_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 10 43 = (-341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 10 43 = (87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 10 43 = (-11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 10 43 = (3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_15_1 (l : Fin 8) : Cq l 15 1 = ([(8809 / 500000 : ℚ), (7391 / 1000000 : ℚ), (-3223 / 1000000 : ℚ), (19 / 20000 : ℚ), (-1 / 4000 : ℚ), (63 / 1000000 : ℚ), (-1 / 62500 : ℚ), (1 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_15_1 (z : ℝ) : A48 z 15 1 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 15 1 = (8809 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_15_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 15 1 = (7391 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 15 1 = (-3223 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 15 1 = (19 / 20000 : ℝ) := by
    rw [Cj_cast, pairC_15_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 15 1 = (-1 / 4000 : ℝ) := by
    rw [Cj_cast, pairC_15_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 15 1 = (63 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 15 1 = (-1 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_15_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 15 1 = (1 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_15_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_20_1 (l : Fin 8) : Cq l 20 1 = ([(4141 / 500000 : ℚ), (3469 / 1000000 : ℚ), (-303 / 200000 : ℚ), (7 / 15625 : ℚ), (-59 / 500000 : ℚ), (3 / 100000 : ℚ), (-7 / 1000000 : ℚ), (1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_20_1 (z : ℝ) : A48 z 20 1 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 20 1 = (4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 20 1 = (3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_20_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 20 1 = (-303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_20_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 20 1 = (7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_20_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 20 1 = (-59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 20 1 = (3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_20_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 20 1 = (-7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_20_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 20 1 = (1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_26_1 (l : Fin 8) : Cq l 26 1 = ([(3493 / 1000000 : ℚ), (19 / 15625 : ℚ), (-541 / 1000000 : ℚ), (79 / 500000 : ℚ), (-41 / 1000000 : ℚ), (1 / 100000 : ℚ), (-3 / 1000000 : ℚ), (1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_26_1 (z : ℝ) : A48 z 26 1 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 26 1 = (3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 26 1 = (19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_26_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 26 1 = (-541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 26 1 = (79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_26_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 26 1 = (-41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 26 1 = (1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_26_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 26 1 = (-3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 26 1 = (1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_28_1 (l : Fin 8) : Cq l 28 1 = ([(-3493 / 1000000 : ℚ), (-19 / 15625 : ℚ), (541 / 1000000 : ℚ), (-79 / 500000 : ℚ), (41 / 1000000 : ℚ), (-1 / 100000 : ℚ), (3 / 1000000 : ℚ), (-1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_28_1 (z : ℝ) : A48 z 28 1 = (-3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 28 1 = (-3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_28_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 28 1 = (-19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_28_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 28 1 = (541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_28_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 28 1 = (-79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_28_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 28 1 = (41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_28_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 28 1 = (-1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_28_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 28 1 = (3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_28_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 28 1 = (-1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_28_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_35_1 (l : Fin 8) : Cq l 35 1 = ([(-4141 / 500000 : ℚ), (-3469 / 1000000 : ℚ), (303 / 200000 : ℚ), (-7 / 15625 : ℚ), (59 / 500000 : ℚ), (-3 / 100000 : ℚ), (7 / 1000000 : ℚ), (-1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_35_1 (z : ℝ) : A48 z 35 1 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 35 1 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_35_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 35 1 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_35_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 35 1 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_35_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 35 1 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_35_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 35 1 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_35_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 35 1 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_35_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 35 1 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_35_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 35 1 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_35_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_36_1 (l : Fin 8) : Cq l 36 1 = ([(-8809 / 500000 : ℚ), (-7391 / 1000000 : ℚ), (3223 / 1000000 : ℚ), (-19 / 20000 : ℚ), (1 / 4000 : ℚ), (-63 / 1000000 : ℚ), (1 / 62500 : ℚ), (-1 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_36_1 (z : ℝ) : A48 z 36 1 = (-8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 36 1 = (-8809 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_36_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 36 1 = (-7391 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_36_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 36 1 = (3223 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_36_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 36 1 = (-19 / 20000 : ℝ) := by
    rw [Cj_cast, pairC_36_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 36 1 = (1 / 4000 : ℝ) := by
    rw [Cj_cast, pairC_36_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 36 1 = (-63 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_36_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 36 1 = (1 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_36_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 36 1 = (-1 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_36_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_43_1 (l : Fin 8) : Cq l 43 1 = ([(-4141 / 500000 : ℚ), (-3469 / 1000000 : ℚ), (303 / 200000 : ℚ), (-7 / 15625 : ℚ), (59 / 500000 : ℚ), (-3 / 100000 : ℚ), (7 / 1000000 : ℚ), (-1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_43_1 (z : ℝ) : A48 z 43 1 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 43 1 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_43_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 43 1 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_43_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 43 1 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_43_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 43 1 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_43_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 43 1 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_43_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 43 1 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_43_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 43 1 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_43_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 43 1 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_43_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairB_10_1 (z : ℝ) : B48 z 10 1 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (-3469 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (303 / 50000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-42 / 15625 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (59 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-3 / 10000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (21 / 250000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 250000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
  have h0 : Cj 0 10 1 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 10 1 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 10 1 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_10_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 10 1 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_10_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 10 1 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 10 1 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_10_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 10 1 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_10_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 10 1 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_10_1]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring


end CPhysUnit557Dense10Polynomial656
