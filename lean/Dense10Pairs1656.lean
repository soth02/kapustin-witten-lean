import Dense10FirstPairs657
set_option autoImplicit false
open KWCPhys363 CPhysUnit557Rows10_11Clearing272 CPhysUnit557ModeBlockCompression275
open scoped Matrix BigOperators
namespace CPhysUnit557Dense10Polynomial656

theorem pairC_5_5 (l : Fin 8) : Cq l 5 5 = ([(3493 / 1000000 : ℚ), (19 / 15625 : ℚ), (-541 / 1000000 : ℚ), (79 / 500000 : ℚ), (-41 / 1000000 : ℚ), (1 / 100000 : ℚ), (-3 / 1000000 : ℚ), (1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_5_5 (z : ℝ) : A48 z 5 5 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 5 5 = (3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_5]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 5 5 = (19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_5_5]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 5 5 = (-541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_5]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 5 5 = (79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_5_5]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 5 5 = (-41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_5]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 5 5 = (1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_5_5]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 5 5 = (-3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_5]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 5 5 = (1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_5]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_5_15 (l : Fin 8) : Cq l 5 15 = ([(8809 / 500000 : ℚ), (7391 / 1000000 : ℚ), (-3223 / 1000000 : ℚ), (19 / 20000 : ℚ), (-1 / 4000 : ℚ), (63 / 1000000 : ℚ), (-1 / 62500 : ℚ), (1 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_5_15 (z : ℝ) : A48 z 5 15 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 5 15 = (8809 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_5_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 5 15 = (7391 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 5 15 = (-3223 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 5 15 = (19 / 20000 : ℝ) := by
    rw [Cj_cast, pairC_5_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 5 15 = (-1 / 4000 : ℝ) := by
    rw [Cj_cast, pairC_5_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 5 15 = (63 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 5 15 = (-1 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_5_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 5 15 = (1 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_5_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_5_20 (l : Fin 8) : Cq l 5 20 = ([(4141 / 500000 : ℚ), (3469 / 1000000 : ℚ), (-303 / 200000 : ℚ), (7 / 15625 : ℚ), (-59 / 500000 : ℚ), (3 / 100000 : ℚ), (-7 / 1000000 : ℚ), (1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_5_20 (z : ℝ) : A48 z 5 20 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 5 20 = (4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_5_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 5 20 = (3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 5 20 = (-303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_5_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 5 20 = (7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_5_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 5 20 = (-59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_5_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 5 20 = (3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_5_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 5 20 = (-7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 5 20 = (1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_5_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_5_26 (l : Fin 8) : Cq l 5 26 = ([(3493 / 1000000 : ℚ), (19 / 15625 : ℚ), (-541 / 1000000 : ℚ), (79 / 500000 : ℚ), (-41 / 1000000 : ℚ), (1 / 100000 : ℚ), (-3 / 1000000 : ℚ), (1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_5_26 (z : ℝ) : A48 z 5 26 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 5 26 = (3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 5 26 = (19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_5_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 5 26 = (-541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 5 26 = (79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_5_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 5 26 = (-41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 5 26 = (1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_5_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 5 26 = (-3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 5 26 = (1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_5_28 (l : Fin 8) : Cq l 5 28 = ([(-3493 / 1000000 : ℚ), (-19 / 15625 : ℚ), (541 / 1000000 : ℚ), (-79 / 500000 : ℚ), (41 / 1000000 : ℚ), (-1 / 100000 : ℚ), (3 / 1000000 : ℚ), (-1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_5_28 (z : ℝ) : A48 z 5 28 = (-3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 5 28 = (-3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 5 28 = (-19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_5_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 5 28 = (541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 5 28 = (-79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_5_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 5 28 = (41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 5 28 = (-1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_5_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 5 28 = (3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 5 28 = (-1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_5_35 (l : Fin 8) : Cq l 5 35 = ([(-4141 / 500000 : ℚ), (-3469 / 1000000 : ℚ), (303 / 200000 : ℚ), (-7 / 15625 : ℚ), (59 / 500000 : ℚ), (-3 / 100000 : ℚ), (7 / 1000000 : ℚ), (-1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_5_35 (z : ℝ) : A48 z 5 35 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 5 35 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_5_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 5 35 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 5 35 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_5_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 5 35 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_5_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 5 35 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_5_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 5 35 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_5_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 5 35 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 5 35 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_5_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_5_36 (l : Fin 8) : Cq l 5 36 = ([(-8809 / 500000 : ℚ), (-7391 / 1000000 : ℚ), (3223 / 1000000 : ℚ), (-19 / 20000 : ℚ), (1 / 4000 : ℚ), (-63 / 1000000 : ℚ), (1 / 62500 : ℚ), (-1 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_5_36 (z : ℝ) : A48 z 5 36 = (-8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 5 36 = (-8809 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_5_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 5 36 = (-7391 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 5 36 = (3223 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 5 36 = (-19 / 20000 : ℝ) := by
    rw [Cj_cast, pairC_5_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 5 36 = (1 / 4000 : ℝ) := by
    rw [Cj_cast, pairC_5_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 5 36 = (-63 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 5 36 = (1 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_5_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 5 36 = (-1 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_5_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_5_43 (l : Fin 8) : Cq l 5 43 = ([(-4141 / 500000 : ℚ), (-3469 / 1000000 : ℚ), (303 / 200000 : ℚ), (-7 / 15625 : ℚ), (59 / 500000 : ℚ), (-3 / 100000 : ℚ), (7 / 1000000 : ℚ), (-1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_5_43 (z : ℝ) : A48 z 5 43 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 5 43 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_5_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 5 43 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 5 43 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_5_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 5 43 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_5_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 5 43 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_5_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 5 43 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_5_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 5 43 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_5_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 5 43 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_5_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_15_15 (l : Fin 8) : Cq l 15 15 = ([(5487 / 62500 : ℚ), (1803 / 40000 : ℚ), (-19337 / 1000000 : ℚ), (359 / 62500 : ℚ), (-1529 / 1000000 : ℚ), (39 / 100000 : ℚ), (-49 / 500000 : ℚ), (3 / 125000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_15_15 (z : ℝ) : A48 z 15 15 = (5487 / 62500 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1803 / 40000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-19337 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (359 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1529 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (39 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-49 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 125000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 15 15 = (5487 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_15_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 15 15 = (1803 / 40000 : ℝ) := by
    rw [Cj_cast, pairC_15_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 15 15 = (-19337 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 15 15 = (359 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_15_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 15 15 = (-1529 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 15 15 = (39 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_15_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 15 15 = (-49 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_15_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 15 15 = (3 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_15_15]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_15_20 (l : Fin 8) : Cq l 15 20 = ([(20653 / 500000 : ℚ), (21171 / 1000000 : ℚ), (-9099 / 1000000 : ℚ), (2707 / 1000000 : ℚ), (-361 / 500000 : ℚ), (37 / 200000 : ℚ), (-23 / 500000 : ℚ), (3 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_15_20 (z : ℝ) : A48 z 15 20 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 15 20 = (20653 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_15_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 15 20 = (21171 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 15 20 = (-9099 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 15 20 = (2707 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 15 20 = (-361 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_15_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 15 20 = (37 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_15_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 15 20 = (-23 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_15_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 15 20 = (3 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_15_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_15_26 (l : Fin 8) : Cq l 15 26 = ([(8809 / 500000 : ℚ), (7391 / 1000000 : ℚ), (-3223 / 1000000 : ℚ), (19 / 20000 : ℚ), (-1 / 4000 : ℚ), (63 / 1000000 : ℚ), (-1 / 62500 : ℚ), (1 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_15_26 (z : ℝ) : A48 z 15 26 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 15 26 = (8809 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_15_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 15 26 = (7391 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 15 26 = (-3223 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 15 26 = (19 / 20000 : ℝ) := by
    rw [Cj_cast, pairC_15_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 15 26 = (-1 / 4000 : ℝ) := by
    rw [Cj_cast, pairC_15_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 15 26 = (63 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 15 26 = (-1 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_15_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 15 26 = (1 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_15_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_15_28 (l : Fin 8) : Cq l 15 28 = ([(-8809 / 500000 : ℚ), (-7391 / 1000000 : ℚ), (3223 / 1000000 : ℚ), (-19 / 20000 : ℚ), (1 / 4000 : ℚ), (-63 / 1000000 : ℚ), (1 / 62500 : ℚ), (-1 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_15_28 (z : ℝ) : A48 z 15 28 = (-8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 15 28 = (-8809 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_15_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 15 28 = (-7391 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 15 28 = (3223 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 15 28 = (-19 / 20000 : ℝ) := by
    rw [Cj_cast, pairC_15_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 15 28 = (1 / 4000 : ℝ) := by
    rw [Cj_cast, pairC_15_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 15 28 = (-63 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 15 28 = (1 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_15_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 15 28 = (-1 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_15_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_15_35 (l : Fin 8) : Cq l 15 35 = ([(-20653 / 500000 : ℚ), (-21171 / 1000000 : ℚ), (9099 / 1000000 : ℚ), (-2707 / 1000000 : ℚ), (361 / 500000 : ℚ), (-37 / 200000 : ℚ), (23 / 500000 : ℚ), (-3 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_15_35 (z : ℝ) : A48 z 15 35 = (-20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 15 35 = (-20653 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_15_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 15 35 = (-21171 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 15 35 = (9099 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 15 35 = (-2707 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 15 35 = (361 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_15_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 15 35 = (-37 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_15_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 15 35 = (23 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_15_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 15 35 = (-3 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_15_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_15_36 (l : Fin 8) : Cq l 15 36 = ([(-5487 / 62500 : ℚ), (-1803 / 40000 : ℚ), (19337 / 1000000 : ℚ), (-359 / 62500 : ℚ), (1529 / 1000000 : ℚ), (-39 / 100000 : ℚ), (49 / 500000 : ℚ), (-3 / 125000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_15_36 (z : ℝ) : A48 z 15 36 = (-5487 / 62500 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-1803 / 40000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (19337 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-359 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (1529 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-39 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (49 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 125000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 15 36 = (-5487 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_15_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 15 36 = (-1803 / 40000 : ℝ) := by
    rw [Cj_cast, pairC_15_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 15 36 = (19337 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 15 36 = (-359 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_15_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 15 36 = (1529 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 15 36 = (-39 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_15_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 15 36 = (49 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_15_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 15 36 = (-3 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_15_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_15_43 (l : Fin 8) : Cq l 15 43 = ([(-20653 / 500000 : ℚ), (-21171 / 1000000 : ℚ), (9099 / 1000000 : ℚ), (-2707 / 1000000 : ℚ), (361 / 500000 : ℚ), (-37 / 200000 : ℚ), (23 / 500000 : ℚ), (-3 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_15_43 (z : ℝ) : A48 z 15 43 = (-20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 15 43 = (-20653 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_15_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 15 43 = (-21171 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 15 43 = (9099 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 15 43 = (-2707 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_15_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 15 43 = (361 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_15_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 15 43 = (-37 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_15_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 15 43 = (23 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_15_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 15 43 = (-3 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_15_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_20_20 (l : Fin 8) : Cq l 20 20 = ([(4859 / 250000 : ℚ), (1243 / 125000 : ℚ), (-2141 / 500000 : ℚ), (319 / 250000 : ℚ), (-341 / 1000000 : ℚ), (87 / 1000000 : ℚ), (-11 / 500000 : ℚ), (3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_20_20 (z : ℝ) : A48 z 20 20 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 20 20 = (4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_20_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 20 20 = (1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_20_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 20 20 = (-2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 20 20 = (319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_20_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 20 20 = (-341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_20_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 20 20 = (87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_20_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 20 20 = (-11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 20 20 = (3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_20]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_20_26 (l : Fin 8) : Cq l 20 26 = ([(4141 / 500000 : ℚ), (3469 / 1000000 : ℚ), (-303 / 200000 : ℚ), (7 / 15625 : ℚ), (-59 / 500000 : ℚ), (3 / 100000 : ℚ), (-7 / 1000000 : ℚ), (1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_20_26 (z : ℝ) : A48 z 20 26 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 20 26 = (4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 20 26 = (3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_20_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 20 26 = (-303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_20_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 20 26 = (7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_20_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 20 26 = (-59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 20 26 = (3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_20_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 20 26 = (-7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_20_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 20 26 = (1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_20_28 (l : Fin 8) : Cq l 20 28 = ([(-4141 / 500000 : ℚ), (-3469 / 1000000 : ℚ), (303 / 200000 : ℚ), (-7 / 15625 : ℚ), (59 / 500000 : ℚ), (-3 / 100000 : ℚ), (7 / 1000000 : ℚ), (-1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_20_28 (z : ℝ) : A48 z 20 28 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 20 28 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 20 28 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_20_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 20 28 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_20_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 20 28 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_20_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 20 28 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 20 28 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_20_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 20 28 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_20_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 20 28 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_20_35 (l : Fin 8) : Cq l 20 35 = ([(-4859 / 250000 : ℚ), (-1243 / 125000 : ℚ), (2141 / 500000 : ℚ), (-319 / 250000 : ℚ), (341 / 1000000 : ℚ), (-87 / 1000000 : ℚ), (11 / 500000 : ℚ), (-3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_20_35 (z : ℝ) : A48 z 20 35 = (-4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 20 35 = (-4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_20_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 20 35 = (-1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_20_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 20 35 = (2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 20 35 = (-319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_20_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 20 35 = (341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_20_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 20 35 = (-87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_20_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 20 35 = (11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 20 35 = (-3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_20_36 (l : Fin 8) : Cq l 20 36 = ([(-20653 / 500000 : ℚ), (-21171 / 1000000 : ℚ), (9099 / 1000000 : ℚ), (-2707 / 1000000 : ℚ), (361 / 500000 : ℚ), (-37 / 200000 : ℚ), (23 / 500000 : ℚ), (-3 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_20_36 (z : ℝ) : A48 z 20 36 = (-20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 20 36 = (-20653 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 20 36 = (-21171 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_20_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 20 36 = (9099 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_20_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 20 36 = (-2707 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_20_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 20 36 = (361 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 20 36 = (-37 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_20_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 20 36 = (23 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 20 36 = (-3 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_20_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_20_43 (l : Fin 8) : Cq l 20 43 = ([(-4859 / 250000 : ℚ), (-1243 / 125000 : ℚ), (2141 / 500000 : ℚ), (-319 / 250000 : ℚ), (341 / 1000000 : ℚ), (-87 / 1000000 : ℚ), (11 / 500000 : ℚ), (-3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_20_43 (z : ℝ) : A48 z 20 43 = (-4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 20 43 = (-4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_20_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 20 43 = (-1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_20_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 20 43 = (2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 20 43 = (-319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_20_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 20 43 = (341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_20_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 20 43 = (-87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_20_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 20 43 = (11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 20 43 = (-3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_20_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_26_26 (l : Fin 8) : Cq l 26 26 = ([(3493 / 1000000 : ℚ), (19 / 15625 : ℚ), (-541 / 1000000 : ℚ), (79 / 500000 : ℚ), (-41 / 1000000 : ℚ), (1 / 100000 : ℚ), (-3 / 1000000 : ℚ), (1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_26_26 (z : ℝ) : A48 z 26 26 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 26 26 = (3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 26 26 = (19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_26_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 26 26 = (-541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 26 26 = (79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_26_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 26 26 = (-41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 26 26 = (1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_26_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 26 26 = (-3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 26 26 = (1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_26]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_26_28 (l : Fin 8) : Cq l 26 28 = ([(-3493 / 1000000 : ℚ), (-19 / 15625 : ℚ), (541 / 1000000 : ℚ), (-79 / 500000 : ℚ), (41 / 1000000 : ℚ), (-1 / 100000 : ℚ), (3 / 1000000 : ℚ), (-1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_26_28 (z : ℝ) : A48 z 26 28 = (-3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 26 28 = (-3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 26 28 = (-19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_26_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 26 28 = (541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 26 28 = (-79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_26_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 26 28 = (41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 26 28 = (-1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_26_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 26 28 = (3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 26 28 = (-1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_26_35 (l : Fin 8) : Cq l 26 35 = ([(-4141 / 500000 : ℚ), (-3469 / 1000000 : ℚ), (303 / 200000 : ℚ), (-7 / 15625 : ℚ), (59 / 500000 : ℚ), (-3 / 100000 : ℚ), (7 / 1000000 : ℚ), (-1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_26_35 (z : ℝ) : A48 z 26 35 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 26 35 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_26_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 26 35 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 26 35 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_26_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 26 35 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_26_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 26 35 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_26_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 26 35 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_26_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 26 35 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 26 35 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_26_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_26_36 (l : Fin 8) : Cq l 26 36 = ([(-8809 / 500000 : ℚ), (-7391 / 1000000 : ℚ), (3223 / 1000000 : ℚ), (-19 / 20000 : ℚ), (1 / 4000 : ℚ), (-63 / 1000000 : ℚ), (1 / 62500 : ℚ), (-1 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_26_36 (z : ℝ) : A48 z 26 36 = (-8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 26 36 = (-8809 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_26_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 26 36 = (-7391 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 26 36 = (3223 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 26 36 = (-19 / 20000 : ℝ) := by
    rw [Cj_cast, pairC_26_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 26 36 = (1 / 4000 : ℝ) := by
    rw [Cj_cast, pairC_26_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 26 36 = (-63 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 26 36 = (1 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_26_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 26 36 = (-1 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_26_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_26_43 (l : Fin 8) : Cq l 26 43 = ([(-4141 / 500000 : ℚ), (-3469 / 1000000 : ℚ), (303 / 200000 : ℚ), (-7 / 15625 : ℚ), (59 / 500000 : ℚ), (-3 / 100000 : ℚ), (7 / 1000000 : ℚ), (-1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_26_43 (z : ℝ) : A48 z 26 43 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 26 43 = (-4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_26_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 26 43 = (-3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 26 43 = (303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_26_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 26 43 = (-7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_26_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 26 43 = (59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_26_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 26 43 = (-3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_26_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 26 43 = (7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_26_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 26 43 = (-1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_26_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_28_28 (l : Fin 8) : Cq l 28 28 = ([(3493 / 1000000 : ℚ), (19 / 15625 : ℚ), (-541 / 1000000 : ℚ), (79 / 500000 : ℚ), (-41 / 1000000 : ℚ), (1 / 100000 : ℚ), (-3 / 1000000 : ℚ), (1 / 1000000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_28_28 (z : ℝ) : A48 z 28 28 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 28 28 = (3493 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_28_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 28 28 = (19 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_28_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 28 28 = (-541 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_28_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 28 28 = (79 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_28_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 28 28 = (-41 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_28_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 28 28 = (1 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_28_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 28 28 = (-3 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_28_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 28 28 = (1 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_28_28]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_28_35 (l : Fin 8) : Cq l 28 35 = ([(4141 / 500000 : ℚ), (3469 / 1000000 : ℚ), (-303 / 200000 : ℚ), (7 / 15625 : ℚ), (-59 / 500000 : ℚ), (3 / 100000 : ℚ), (-7 / 1000000 : ℚ), (1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_28_35 (z : ℝ) : A48 z 28 35 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 28 35 = (4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_28_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 28 35 = (3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_28_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 28 35 = (-303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_28_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 28 35 = (7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_28_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 28 35 = (-59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_28_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 28 35 = (3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_28_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 28 35 = (-7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_28_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 28 35 = (1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_28_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_28_36 (l : Fin 8) : Cq l 28 36 = ([(8809 / 500000 : ℚ), (7391 / 1000000 : ℚ), (-3223 / 1000000 : ℚ), (19 / 20000 : ℚ), (-1 / 4000 : ℚ), (63 / 1000000 : ℚ), (-1 / 62500 : ℚ), (1 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_28_36 (z : ℝ) : A48 z 28 36 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 28 36 = (8809 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_28_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 28 36 = (7391 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_28_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 28 36 = (-3223 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_28_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 28 36 = (19 / 20000 : ℝ) := by
    rw [Cj_cast, pairC_28_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 28 36 = (-1 / 4000 : ℝ) := by
    rw [Cj_cast, pairC_28_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 28 36 = (63 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_28_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 28 36 = (-1 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_28_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 28 36 = (1 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_28_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_28_43 (l : Fin 8) : Cq l 28 43 = ([(4141 / 500000 : ℚ), (3469 / 1000000 : ℚ), (-303 / 200000 : ℚ), (7 / 15625 : ℚ), (-59 / 500000 : ℚ), (3 / 100000 : ℚ), (-7 / 1000000 : ℚ), (1 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_28_43 (z : ℝ) : A48 z 28 43 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 28 43 = (4141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_28_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 28 43 = (3469 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_28_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 28 43 = (-303 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_28_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 28 43 = (7 / 15625 : ℝ) := by
    rw [Cj_cast, pairC_28_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 28 43 = (-59 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_28_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 28 43 = (3 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_28_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 28 43 = (-7 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_28_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 28 43 = (1 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_28_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_35_35 (l : Fin 8) : Cq l 35 35 = ([(4859 / 250000 : ℚ), (1243 / 125000 : ℚ), (-2141 / 500000 : ℚ), (319 / 250000 : ℚ), (-341 / 1000000 : ℚ), (87 / 1000000 : ℚ), (-11 / 500000 : ℚ), (3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_35_35 (z : ℝ) : A48 z 35 35 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 35 35 = (4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_35_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 35 35 = (1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_35_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 35 35 = (-2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_35_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 35 35 = (319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_35_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 35 35 = (-341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_35_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 35 35 = (87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_35_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 35 35 = (-11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_35_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 35 35 = (3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_35_35]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_35_36 (l : Fin 8) : Cq l 35 36 = ([(20653 / 500000 : ℚ), (21171 / 1000000 : ℚ), (-9099 / 1000000 : ℚ), (2707 / 1000000 : ℚ), (-361 / 500000 : ℚ), (37 / 200000 : ℚ), (-23 / 500000 : ℚ), (3 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_35_36 (z : ℝ) : A48 z 35 36 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 35 36 = (20653 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_35_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 35 36 = (21171 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_35_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 35 36 = (-9099 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_35_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 35 36 = (2707 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_35_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 35 36 = (-361 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_35_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 35 36 = (37 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_35_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 35 36 = (-23 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_35_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 35 36 = (3 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_35_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_35_43 (l : Fin 8) : Cq l 35 43 = ([(4859 / 250000 : ℚ), (1243 / 125000 : ℚ), (-2141 / 500000 : ℚ), (319 / 250000 : ℚ), (-341 / 1000000 : ℚ), (87 / 1000000 : ℚ), (-11 / 500000 : ℚ), (3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_35_43 (z : ℝ) : A48 z 35 43 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 35 43 = (4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_35_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 35 43 = (1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_35_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 35 43 = (-2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_35_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 35 43 = (319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_35_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 35 43 = (-341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_35_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 35 43 = (87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_35_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 35 43 = (-11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_35_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 35 43 = (3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_35_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_36_36 (l : Fin 8) : Cq l 36 36 = ([(5487 / 62500 : ℚ), (1803 / 40000 : ℚ), (-19337 / 1000000 : ℚ), (359 / 62500 : ℚ), (-1529 / 1000000 : ℚ), (39 / 100000 : ℚ), (-49 / 500000 : ℚ), (3 / 125000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_36_36 (z : ℝ) : A48 z 36 36 = (5487 / 62500 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1803 / 40000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-19337 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (359 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1529 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (39 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-49 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 125000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 36 36 = (5487 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_36_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 36 36 = (1803 / 40000 : ℝ) := by
    rw [Cj_cast, pairC_36_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 36 36 = (-19337 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_36_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 36 36 = (359 / 62500 : ℝ) := by
    rw [Cj_cast, pairC_36_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 36 36 = (-1529 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_36_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 36 36 = (39 / 100000 : ℝ) := by
    rw [Cj_cast, pairC_36_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 36 36 = (-49 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_36_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 36 36 = (3 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_36_36]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_36_43 (l : Fin 8) : Cq l 36 43 = ([(20653 / 500000 : ℚ), (21171 / 1000000 : ℚ), (-9099 / 1000000 : ℚ), (2707 / 1000000 : ℚ), (-361 / 500000 : ℚ), (37 / 200000 : ℚ), (-23 / 500000 : ℚ), (3 / 250000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_36_43 (z : ℝ) : A48 z 36 43 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 36 43 = (20653 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_36_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 36 43 = (21171 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_36_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 36 43 = (-9099 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_36_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 36 43 = (2707 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_36_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 36 43 = (-361 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_36_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 36 43 = (37 / 200000 : ℝ) := by
    rw [Cj_cast, pairC_36_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 36 43 = (-23 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_36_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 36 43 = (3 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_36_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairC_43_43 (l : Fin 8) : Cq l 43 43 = ([(4859 / 250000 : ℚ), (1243 / 125000 : ℚ), (-2141 / 500000 : ℚ), (319 / 250000 : ℚ), (-341 / 1000000 : ℚ), (87 / 1000000 : ℚ), (-11 / 500000 : ℚ), (3 / 500000 : ℚ)] : List ℚ).getD l.val 0 := by
  fin_cases l <;> decide +kernel

theorem pairA_43_43 (z : ℝ) : A48 z 43 43 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  have h0 : Cj 0 43 43 = (4859 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_43_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h1 : Cj 1 43 43 = (1243 / 125000 : ℝ) := by
    rw [Cj_cast, pairC_43_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h2 : Cj 2 43 43 = (-2141 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_43_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h3 : Cj 3 43 43 = (319 / 250000 : ℝ) := by
    rw [Cj_cast, pairC_43_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h4 : Cj 4 43 43 = (-341 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_43_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h5 : Cj 5 43 43 = (87 / 1000000 : ℝ) := by
    rw [Cj_cast, pairC_43_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h6 : Cj 6 43 43 = (-11 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_43_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  have h7 : Cj 7 43 43 = (3 / 500000 : ℝ) := by
    rw [Cj_cast, pairC_43_43]
    norm_num [Fin.coe_ofNat_eq_mod]
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring

theorem pairA_1_5 (z : ℝ) : A48 z 1 5 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 1 5]
  exact pairA_5_1 z

theorem pairA_1_10 (z : ℝ) : A48 z 1 10 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 1 10]
  exact pairA_10_1 z

theorem pairA_1_15 (z : ℝ) : A48 z 1 15 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 1 15]
  exact pairA_15_1 z

theorem pairA_1_20 (z : ℝ) : A48 z 1 20 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 1 20]
  exact pairA_20_1 z

theorem pairA_1_26 (z : ℝ) : A48 z 1 26 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 1 26]
  exact pairA_26_1 z

theorem pairA_1_28 (z : ℝ) : A48 z 1 28 = (-3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 1 28]
  exact pairA_28_1 z

theorem pairA_1_35 (z : ℝ) : A48 z 1 35 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 1 35]
  exact pairA_35_1 z

theorem pairA_1_36 (z : ℝ) : A48 z 1 36 = (-8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 1 36]
  exact pairA_36_1 z

theorem pairA_1_43 (z : ℝ) : A48 z 1 43 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 1 43]
  exact pairA_43_1 z

theorem pairA_5_10 (z : ℝ) : A48 z 5 10 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 5 10]
  exact pairA_10_5 z

theorem pairA_15_5 (z : ℝ) : A48 z 15 5 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 15 5]
  exact pairA_5_15 z

theorem pairA_15_10 (z : ℝ) : A48 z 15 10 = (-20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 15 10]
  exact pairA_10_15 z

theorem pairA_20_5 (z : ℝ) : A48 z 20 5 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 20 5]
  exact pairA_5_20 z

theorem pairA_20_10 (z : ℝ) : A48 z 20 10 = (-4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 20 10]
  exact pairA_10_20 z

theorem pairA_20_15 (z : ℝ) : A48 z 20 15 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 20 15]
  exact pairA_15_20 z

theorem pairA_26_5 (z : ℝ) : A48 z 26 5 = (3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 26 5]
  exact pairA_5_26 z

theorem pairA_26_10 (z : ℝ) : A48 z 26 10 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 26 10]
  exact pairA_10_26 z

theorem pairA_26_15 (z : ℝ) : A48 z 26 15 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 26 15]
  exact pairA_15_26 z

theorem pairA_26_20 (z : ℝ) : A48 z 26 20 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 26 20]
  exact pairA_20_26 z

theorem pairA_28_5 (z : ℝ) : A48 z 28 5 = (-3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 28 5]
  exact pairA_5_28 z

theorem pairA_28_10 (z : ℝ) : A48 z 28 10 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 28 10]
  exact pairA_10_28 z

theorem pairA_28_15 (z : ℝ) : A48 z 28 15 = (-8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 28 15]
  exact pairA_15_28 z

theorem pairA_28_20 (z : ℝ) : A48 z 28 20 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 28 20]
  exact pairA_20_28 z

theorem pairA_28_26 (z : ℝ) : A48 z 28 26 = (-3493 / 1000000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-19 / 15625 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (541 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-79 / 500000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (41 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-1 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (3 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 1000000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 28 26]
  exact pairA_26_28 z

theorem pairA_35_5 (z : ℝ) : A48 z 35 5 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 35 5]
  exact pairA_5_35 z

theorem pairA_35_10 (z : ℝ) : A48 z 35 10 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 35 10]
  exact pairA_10_35 z

theorem pairA_35_15 (z : ℝ) : A48 z 35 15 = (-20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 35 15]
  exact pairA_15_35 z

theorem pairA_35_20 (z : ℝ) : A48 z 35 20 = (-4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 35 20]
  exact pairA_20_35 z

theorem pairA_35_26 (z : ℝ) : A48 z 35 26 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 35 26]
  exact pairA_26_35 z

theorem pairA_35_28 (z : ℝ) : A48 z 35 28 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 35 28]
  exact pairA_28_35 z

theorem pairA_36_5 (z : ℝ) : A48 z 36 5 = (-8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 36 5]
  exact pairA_5_36 z

theorem pairA_36_10 (z : ℝ) : A48 z 36 10 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 36 10]
  exact pairA_10_36 z

theorem pairA_36_15 (z : ℝ) : A48 z 36 15 = (-5487 / 62500 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-1803 / 40000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (19337 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-359 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (1529 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-39 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (49 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 125000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 36 15]
  exact pairA_15_36 z

theorem pairA_36_20 (z : ℝ) : A48 z 36 20 = (-20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 36 20]
  exact pairA_20_36 z

theorem pairA_36_26 (z : ℝ) : A48 z 36 26 = (-8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 36 26]
  exact pairA_26_36 z

theorem pairA_36_28 (z : ℝ) : A48 z 36 28 = (8809 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (7391 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-3223 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (19 / 20000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-1 / 4000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (63 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-1 / 62500 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 36 28]
  exact pairA_28_36 z

theorem pairA_36_35 (z : ℝ) : A48 z 36 35 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 36 35]
  exact pairA_35_36 z

theorem pairA_43_5 (z : ℝ) : A48 z 43 5 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 43 5]
  exact pairA_5_43 z

theorem pairA_43_10 (z : ℝ) : A48 z 43 10 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 43 10]
  exact pairA_10_43 z

theorem pairA_43_15 (z : ℝ) : A48 z 43 15 = (-20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 43 15]
  exact pairA_15_43 z

theorem pairA_43_20 (z : ℝ) : A48 z 43 20 = (-4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 43 20]
  exact pairA_20_43 z

theorem pairA_43_26 (z : ℝ) : A48 z 43 26 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 43 26]
  exact pairA_26_43 z

theorem pairA_43_28 (z : ℝ) : A48 z 43 28 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 43 28]
  exact pairA_28_43 z

theorem pairA_43_35 (z : ℝ) : A48 z 43 35 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 43 35]
  exact pairA_35_43 z

theorem pairA_43_36 (z : ℝ) : A48 z 43 36 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [A_symm z 43 36]
  exact pairA_36_43 z

theorem pairB_10_5 (z : ℝ) : B48 z 10 5 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (-3469 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (303 / 50000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-42 / 15625 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (59 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-3 / 10000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (21 / 250000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 250000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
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
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring


theorem pairB_10_10 (z : ℝ) : B48 z 10 10 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (1243 / 62500 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-2141 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (957 / 125000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-341 / 125000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (87 / 100000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-33 / 125000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (21 / 250000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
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
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring


theorem pairB_10_15 (z : ℝ) : B48 z 10 15 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (-21171 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (9099 / 250000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-8121 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (361 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-37 / 20000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (69 / 125000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-21 / 125000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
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
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring


theorem pairB_10_20 (z : ℝ) : B48 z 10 20 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (-1243 / 62500 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (2141 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-957 / 125000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (341 / 125000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-87 / 100000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (33 / 125000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-21 / 250000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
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
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring


theorem pairB_10_26 (z : ℝ) : B48 z 10 26 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (-3469 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (303 / 50000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-42 / 15625 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (59 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-3 / 10000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (21 / 250000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 250000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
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
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring


theorem pairB_10_28 (z : ℝ) : B48 z 10 28 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (3469 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-303 / 50000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (42 / 15625 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-59 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (3 / 10000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-21 / 250000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 250000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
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
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring


theorem pairB_10_35 (z : ℝ) : B48 z 10 35 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (1243 / 62500 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-2141 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (957 / 125000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-341 / 125000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (87 / 100000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-33 / 125000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (21 / 250000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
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
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring


theorem pairB_10_36 (z : ℝ) : B48 z 10 36 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (21171 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-9099 / 250000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (8121 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-361 / 62500 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (37 / 20000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-69 / 125000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (21 / 125000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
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
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring


theorem pairB_10_43 (z : ℝ) : B48 z 10 43 = (0 : ℝ) * (e z) ^ 0 * (d z) ^ 8 + (1243 / 62500 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-2141 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (957 / 125000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-341 / 125000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (87 / 100000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-33 / 125000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (21 / 250000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 := by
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
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod, h0, h1, h2, h3, h4, h5, h6, h7]
  <;> ring


end CPhysUnit557Dense10Polynomial656
