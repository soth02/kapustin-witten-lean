import CPhysUnit557RawResidualExpansion240
import CPhysUnit557ConcreteCorrection239Values
import CPhysMeridianQuarticNormalForm237
import Cert557
import CPhysUnit557Rows06_07Correction272
import CPhysUnit557Rows06_07Lambda272
import CPhysUnit557Rows06_07Scalar272
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557Rows06_07Clearing272



theorem correction_products_6 (h : ℝ) (j : Fin (24+24)) :
    (Λ * Corr h) 6 j = 0 ∧ (Corr h * Λ) 6 j = 0 ∧ (Corr h * Corr h) 6 j = 0 := by
  constructor
  · simp only [Matrix.mul_apply, lambda_row_6]
    simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [Corr_row_6, Corr_row_45, mul_zero, add_zero]
  · constructor <;> simp only [Matrix.mul_apply, Corr_row_6, zero_mul, Finset.sum_const_zero]

theorem correction_products_30 (h : ℝ) (j : Fin (24+24)) :
    (Λ * Corr h) 30 j = 0 ∧ (Corr h * Λ) 30 j = 0 ∧ (Corr h * Corr h) 30 j = 0 := by
  constructor
  · simp only [Matrix.mul_apply, lambda_row_30]
    simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [Corr_row_21, Corr_row_30, mul_zero, add_zero]
  · constructor <;> simp only [Matrix.mul_apply, Corr_row_30, zero_mul, Finset.sum_const_zero]

theorem correction_products_7 (h : ℝ) (j : Fin (24+24)) :
    (Λ * Corr h) 7 j = 0 ∧ (Corr h * Λ) 7 j = 0 ∧ (Corr h * Corr h) 7 j = 0 := by
  constructor
  · simp only [Matrix.mul_apply, lambda_row_7]
    simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [Corr_row_7, Corr_row_23, Corr_row_32, Corr_row_46, mul_zero, add_zero]
  · constructor <;> simp only [Matrix.mul_apply, Corr_row_7, zero_mul, Finset.sum_const_zero]

theorem correction_products_31 (h : ℝ) (j : Fin (24+24)) :
    (Λ * Corr h) 31 j = 0 ∧ (Corr h * Λ) 31 j = 0 ∧ (Corr h * Corr h) 31 j = 0 := by
  constructor
  · simp only [Matrix.mul_apply, lambda_row_31]
    simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [Corr_row_8, Corr_row_22, Corr_row_31, Corr_row_47, mul_zero, add_zero]
  · constructor <;> simp only [Matrix.mul_apply, Corr_row_31, zero_mul, Finset.sum_const_zero]





noncomputable def extra (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (4 * Complex.I / (q h : ℂ)) •
    ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L) -
    (((4 * p h / (q h) ^ 2 : ℝ) : ℂ)) •
      (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L)

theorem extra_entry (h : ℝ) (i j : Fin 24) :
    extra h i j = ((4 / q h * (G * L) i j - 4 * p h / (q h) ^ 2 * (L * L) i j : ℝ) : ℂ) +
      Complex.I * ((4 / q h * L i j : ℝ) : ℂ) := by
  simp only [extra, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    ← CPhysOutputHermitianSymmetries134.lift_mul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  push_cast
  ring_nf <;> simp [Complex.I_sq] <;> ring

theorem H_entry (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (i j : Fin (24+24))
    (hc : Corr h i j = 0) (hcp : Corrp h i j = 0)
    (hp : (Λ * Corr h) i j = 0 ∧ (Corr h * Λ) i j = 0 ∧ (Corr h * Corr h) i j = 0) :
    H h i j = (h ^ 2 * (q h) ^ 2)⁻¹ * rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) i j +
      α * ((CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) i j + 2 * Λ i j + (1 : Mat48) i j) +
      ((α / 4 - δ) / h ^ 2) * (1 : Mat48) i j + rho (extra h) i j := by
  rw [H_expand h hh0 hh1]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hc, hcp, hp.1, hp.2.1, hp.2.2,
    mul_zero, add_zero, sub_zero, extra]

theorem GL_entry_6 (j : Fin 24) : (G * L) 6 j = 0 := GL_row_6 j

theorem GL_entry_7 (j : Fin 24) : (G * L) 7 j = (if j = 7 then -1 else 0) + (if j = 23 then -1 else 0) := GL_row_7 j

theorem LL_entry_6 (j : Fin 24) : (L * L) 6 j = 0 := LL_row_6 j

theorem LL_entry_7 (j : Fin 24) : (L * L) 7 j = (if j = 7 then -1 else 0) := LL_row_7 j

theorem H_value_6_0 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 0 = (if (0 : Fin (24+24)) = 6 then d6 h else 0) + (if (0 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 0 (Corr_row_6 h 0) (Corrp_row_6 h 0) (correction_products_6 h 0)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 0 = ZPN209.litN h (s h) 6 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 0).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 0 = (extra h 6 0).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_1 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 1 = (if (1 : Fin (24+24)) = 6 then d6 h else 0) + (if (1 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 1 (Corr_row_6 h 1) (Corrp_row_6 h 1) (correction_products_6 h 1)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 1 = ZPN209.litN h (s h) 6 1 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 1).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 1 = (extra h 6 1).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_2 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 2 = (if (2 : Fin (24+24)) = 6 then d6 h else 0) + (if (2 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 2 (Corr_row_6 h 2) (Corrp_row_6 h 2) (correction_products_6 h 2)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 2 = ZPN209.litN h (s h) 6 2 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 2).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 2 = (extra h 6 2).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_3 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 3 = (if (3 : Fin (24+24)) = 6 then d6 h else 0) + (if (3 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 3 (Corr_row_6 h 3) (Corrp_row_6 h 3) (correction_products_6 h 3)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 3 = ZPN209.litN h (s h) 6 3 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 3).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 3 = (extra h 6 3).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_4 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 4 = (if (4 : Fin (24+24)) = 6 then d6 h else 0) + (if (4 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 4 (Corr_row_6 h 4) (Corrp_row_6 h 4) (correction_products_6 h 4)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 4 = ZPN209.litN h (s h) 6 4 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 4).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 4 = (extra h 6 4).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_5 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 5 = (if (5 : Fin (24+24)) = 6 then d6 h else 0) + (if (5 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 5 (Corr_row_6 h 5) (Corrp_row_6 h 5) (correction_products_6 h 5)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 5 = ZPN209.litN h (s h) 6 5 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 5).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 5 = (extra h 6 5).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_6 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 6 = (if (6 : Fin (24+24)) = 6 then d6 h else 0) + (if (6 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 6 (Corr_row_6 h 6) (Corrp_row_6 h 6) (correction_products_6 h 6)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 6 = ZPN209.litN h (s h) 6 6 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 6).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 6 = (extra h 6 6).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_7 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 7 = (if (7 : Fin (24+24)) = 6 then d6 h else 0) + (if (7 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 7 (Corr_row_6 h 7) (Corrp_row_6 h 7) (correction_products_6 h 7)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 7 = ZPN209.litN h (s h) 6 7 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 7).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 7 = (extra h 6 7).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_8 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 8 = (if (8 : Fin (24+24)) = 6 then d6 h else 0) + (if (8 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 8 (Corr_row_6 h 8) (Corrp_row_6 h 8) (correction_products_6 h 8)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 8 = ZPN209.litN h (s h) 6 8 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 8).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 8 = (extra h 6 8).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_9 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 9 = (if (9 : Fin (24+24)) = 6 then d6 h else 0) + (if (9 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 9 (Corr_row_6 h 9) (Corrp_row_6 h 9) (correction_products_6 h 9)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 9 = ZPN209.litN h (s h) 6 9 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 9).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 9 = (extra h 6 9).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_10 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 10 = (if (10 : Fin (24+24)) = 6 then d6 h else 0) + (if (10 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 10 (Corr_row_6 h 10) (Corrp_row_6 h 10) (correction_products_6 h 10)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 10 = ZPN209.litN h (s h) 6 10 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 10).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 10 = (extra h 6 10).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_11 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 11 = (if (11 : Fin (24+24)) = 6 then d6 h else 0) + (if (11 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 11 (Corr_row_6 h 11) (Corrp_row_6 h 11) (correction_products_6 h 11)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 11 = ZPN209.litN h (s h) 6 11 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 11).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 11 = (extra h 6 11).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_12 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 12 = (if (12 : Fin (24+24)) = 6 then d6 h else 0) + (if (12 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 12 (Corr_row_6 h 12) (Corrp_row_6 h 12) (correction_products_6 h 12)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 12 = ZPN209.litN h (s h) 6 12 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 12).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 12 = (extra h 6 12).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_13 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 13 = (if (13 : Fin (24+24)) = 6 then d6 h else 0) + (if (13 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 13 (Corr_row_6 h 13) (Corrp_row_6 h 13) (correction_products_6 h 13)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 13 = ZPN209.litN h (s h) 6 13 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 13).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 13 = (extra h 6 13).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_14 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 14 = (if (14 : Fin (24+24)) = 6 then d6 h else 0) + (if (14 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 14 (Corr_row_6 h 14) (Corrp_row_6 h 14) (correction_products_6 h 14)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 14 = ZPN209.litN h (s h) 6 14 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 14).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 14 = (extra h 6 14).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_15 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 15 = (if (15 : Fin (24+24)) = 6 then d6 h else 0) + (if (15 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 15 (Corr_row_6 h 15) (Corrp_row_6 h 15) (correction_products_6 h 15)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 15 = ZPN209.litN h (s h) 6 15 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 15).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 15 = (extra h 6 15).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_16 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 16 = (if (16 : Fin (24+24)) = 6 then d6 h else 0) + (if (16 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 16 (Corr_row_6 h 16) (Corrp_row_6 h 16) (correction_products_6 h 16)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 16 = ZPN209.litN h (s h) 6 16 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 16).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 16 = (extra h 6 16).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_17 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 17 = (if (17 : Fin (24+24)) = 6 then d6 h else 0) + (if (17 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 17 (Corr_row_6 h 17) (Corrp_row_6 h 17) (correction_products_6 h 17)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 17 = ZPN209.litN h (s h) 6 17 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 17).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 17 = (extra h 6 17).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_18 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 18 = (if (18 : Fin (24+24)) = 6 then d6 h else 0) + (if (18 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 18 (Corr_row_6 h 18) (Corrp_row_6 h 18) (correction_products_6 h 18)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 18 = ZPN209.litN h (s h) 6 18 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 18).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 18 = (extra h 6 18).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_19 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 19 = (if (19 : Fin (24+24)) = 6 then d6 h else 0) + (if (19 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 19 (Corr_row_6 h 19) (Corrp_row_6 h 19) (correction_products_6 h 19)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 19 = ZPN209.litN h (s h) 6 19 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 19).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 19 = (extra h 6 19).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_20 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 20 = (if (20 : Fin (24+24)) = 6 then d6 h else 0) + (if (20 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 20 (Corr_row_6 h 20) (Corrp_row_6 h 20) (correction_products_6 h 20)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 20 = ZPN209.litN h (s h) 6 20 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 20).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 20 = (extra h 6 20).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_21 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 21 = (if (21 : Fin (24+24)) = 6 then d6 h else 0) + (if (21 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 21 (Corr_row_6 h 21) (Corrp_row_6 h 21) (correction_products_6 h 21)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 21 = ZPN209.litN h (s h) 6 21 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 21).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 21 = (extra h 6 21).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_22 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 22 = (if (22 : Fin (24+24)) = 6 then d6 h else 0) + (if (22 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 22 (Corr_row_6 h 22) (Corrp_row_6 h 22) (correction_products_6 h 22)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 22 = ZPN209.litN h (s h) 6 22 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 22).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 22 = (extra h 6 22).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_23 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 23 = (if (23 : Fin (24+24)) = 6 then d6 h else 0) + (if (23 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 23 (Corr_row_6 h 23) (Corrp_row_6 h 23) (correction_products_6 h 23)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 23 = ZPN209.litN h (s h) 6 23 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 23).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 23 = (extra h 6 23).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_24 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 24 = (if (24 : Fin (24+24)) = 6 then d6 h else 0) + (if (24 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 24 (Corr_row_6 h 24) (Corrp_row_6 h 24) (correction_products_6 h 24)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 24 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 0).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 24 = -(extra h 6 0).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_25 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 25 = (if (25 : Fin (24+24)) = 6 then d6 h else 0) + (if (25 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 25 (Corr_row_6 h 25) (Corrp_row_6 h 25) (correction_products_6 h 25)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 25 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 1).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 25 = -(extra h 6 1).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_26 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 26 = (if (26 : Fin (24+24)) = 6 then d6 h else 0) + (if (26 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 26 (Corr_row_6 h 26) (Corrp_row_6 h 26) (correction_products_6 h 26)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 26 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 2).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 26 = -(extra h 6 2).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_27 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 27 = (if (27 : Fin (24+24)) = 6 then d6 h else 0) + (if (27 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 27 (Corr_row_6 h 27) (Corrp_row_6 h 27) (correction_products_6 h 27)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 27 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 3).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 27 = -(extra h 6 3).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_28 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 28 = (if (28 : Fin (24+24)) = 6 then d6 h else 0) + (if (28 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 28 (Corr_row_6 h 28) (Corrp_row_6 h 28) (correction_products_6 h 28)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 28 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 4).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 28 = -(extra h 6 4).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_29 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 29 = (if (29 : Fin (24+24)) = 6 then d6 h else 0) + (if (29 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 29 (Corr_row_6 h 29) (Corrp_row_6 h 29) (correction_products_6 h 29)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 29 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 5).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 29 = -(extra h 6 5).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_30 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 30 = (if (30 : Fin (24+24)) = 6 then d6 h else 0) + (if (30 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 30 (Corr_row_6 h 30) (Corrp_row_6 h 30) (correction_products_6 h 30)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 30 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 6).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 30 = -(extra h 6 6).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_31 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 31 = (if (31 : Fin (24+24)) = 6 then d6 h else 0) + (if (31 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 31 (Corr_row_6 h 31) (Corrp_row_6 h 31) (correction_products_6 h 31)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 31 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 7).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 31 = -(extra h 6 7).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_32 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 32 = (if (32 : Fin (24+24)) = 6 then d6 h else 0) + (if (32 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 32 (Corr_row_6 h 32) (Corrp_row_6 h 32) (correction_products_6 h 32)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 32 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 8).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 32 = -(extra h 6 8).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_33 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 33 = (if (33 : Fin (24+24)) = 6 then d6 h else 0) + (if (33 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 33 (Corr_row_6 h 33) (Corrp_row_6 h 33) (correction_products_6 h 33)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 33 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 9).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 33 = -(extra h 6 9).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_34 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 34 = (if (34 : Fin (24+24)) = 6 then d6 h else 0) + (if (34 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 34 (Corr_row_6 h 34) (Corrp_row_6 h 34) (correction_products_6 h 34)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 34 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 10).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 34 = -(extra h 6 10).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_35 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 35 = (if (35 : Fin (24+24)) = 6 then d6 h else 0) + (if (35 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 35 (Corr_row_6 h 35) (Corrp_row_6 h 35) (correction_products_6 h 35)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 35 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 11).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 35 = -(extra h 6 11).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_36 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 36 = (if (36 : Fin (24+24)) = 6 then d6 h else 0) + (if (36 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 36 (Corr_row_6 h 36) (Corrp_row_6 h 36) (correction_products_6 h 36)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 36 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 12).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 36 = -(extra h 6 12).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_37 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 37 = (if (37 : Fin (24+24)) = 6 then d6 h else 0) + (if (37 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 37 (Corr_row_6 h 37) (Corrp_row_6 h 37) (correction_products_6 h 37)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 37 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 13).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 37 = -(extra h 6 13).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_38 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 38 = (if (38 : Fin (24+24)) = 6 then d6 h else 0) + (if (38 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 38 (Corr_row_6 h 38) (Corrp_row_6 h 38) (correction_products_6 h 38)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 38 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 14).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 38 = -(extra h 6 14).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_39 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 39 = (if (39 : Fin (24+24)) = 6 then d6 h else 0) + (if (39 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 39 (Corr_row_6 h 39) (Corrp_row_6 h 39) (correction_products_6 h 39)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 39 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 15).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 39 = -(extra h 6 15).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_40 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 40 = (if (40 : Fin (24+24)) = 6 then d6 h else 0) + (if (40 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 40 (Corr_row_6 h 40) (Corrp_row_6 h 40) (correction_products_6 h 40)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 40 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 16).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 40 = -(extra h 6 16).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_41 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 41 = (if (41 : Fin (24+24)) = 6 then d6 h else 0) + (if (41 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 41 (Corr_row_6 h 41) (Corrp_row_6 h 41) (correction_products_6 h 41)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 41 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 17).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 41 = -(extra h 6 17).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_42 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 42 = (if (42 : Fin (24+24)) = 6 then d6 h else 0) + (if (42 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 42 (Corr_row_6 h 42) (Corrp_row_6 h 42) (correction_products_6 h 42)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 42 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 18).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 42 = -(extra h 6 18).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_43 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 43 = (if (43 : Fin (24+24)) = 6 then d6 h else 0) + (if (43 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 43 (Corr_row_6 h 43) (Corrp_row_6 h 43) (correction_products_6 h 43)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 43 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 19).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 43 = -(extra h 6 19).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_44 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 44 = (if (44 : Fin (24+24)) = 6 then d6 h else 0) + (if (44 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 44 (Corr_row_6 h 44) (Corrp_row_6 h 44) (correction_products_6 h 44)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 44 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 20).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 44 = -(extra h 6 20).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_45 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 45 = (if (45 : Fin (24+24)) = 6 then d6 h else 0) + (if (45 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 45 (Corr_row_6 h 45) (Corrp_row_6 h 45) (correction_products_6 h 45)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 45 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 21).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 45 = -(extra h 6 21).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_46 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 46 = (if (46 : Fin (24+24)) = 6 then d6 h else 0) + (if (46 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 46 (Corr_row_6 h 46) (Corrp_row_6 h 46) (correction_products_6 h 46)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 46 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 22).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 46 = -(extra h 6 22).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_6_47 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 6 47 = (if (47 : Fin (24+24)) = 6 then d6 h else 0) + (if (47 : Fin (24+24)) = 45 then 4 * α else 0) := by
  rw [H_entry h hh0 hh1 6 47 (Corr_row_6 h 47) (Corrp_row_6 h 47) (correction_products_6 h 47)]
  rw [mode_square_row_6, lambda_row_6]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 6 47 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 23).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 6 47 = -(extra h 6 23).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_row_6 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (j : Fin (24+24)) : H h 6 j = (if j = 6 then d6 h else 0) + (if j = 45 then 4 * α else 0) := by
  fin_cases j
  · exact H_value_6_0 h hh0 hh1
  · exact H_value_6_1 h hh0 hh1
  · exact H_value_6_2 h hh0 hh1
  · exact H_value_6_3 h hh0 hh1
  · exact H_value_6_4 h hh0 hh1
  · exact H_value_6_5 h hh0 hh1
  · exact H_value_6_6 h hh0 hh1
  · exact H_value_6_7 h hh0 hh1
  · exact H_value_6_8 h hh0 hh1
  · exact H_value_6_9 h hh0 hh1
  · exact H_value_6_10 h hh0 hh1
  · exact H_value_6_11 h hh0 hh1
  · exact H_value_6_12 h hh0 hh1
  · exact H_value_6_13 h hh0 hh1
  · exact H_value_6_14 h hh0 hh1
  · exact H_value_6_15 h hh0 hh1
  · exact H_value_6_16 h hh0 hh1
  · exact H_value_6_17 h hh0 hh1
  · exact H_value_6_18 h hh0 hh1
  · exact H_value_6_19 h hh0 hh1
  · exact H_value_6_20 h hh0 hh1
  · exact H_value_6_21 h hh0 hh1
  · exact H_value_6_22 h hh0 hh1
  · exact H_value_6_23 h hh0 hh1
  · exact H_value_6_24 h hh0 hh1
  · exact H_value_6_25 h hh0 hh1
  · exact H_value_6_26 h hh0 hh1
  · exact H_value_6_27 h hh0 hh1
  · exact H_value_6_28 h hh0 hh1
  · exact H_value_6_29 h hh0 hh1
  · exact H_value_6_30 h hh0 hh1
  · exact H_value_6_31 h hh0 hh1
  · exact H_value_6_32 h hh0 hh1
  · exact H_value_6_33 h hh0 hh1
  · exact H_value_6_34 h hh0 hh1
  · exact H_value_6_35 h hh0 hh1
  · exact H_value_6_36 h hh0 hh1
  · exact H_value_6_37 h hh0 hh1
  · exact H_value_6_38 h hh0 hh1
  · exact H_value_6_39 h hh0 hh1
  · exact H_value_6_40 h hh0 hh1
  · exact H_value_6_41 h hh0 hh1
  · exact H_value_6_42 h hh0 hh1
  · exact H_value_6_43 h hh0 hh1
  · exact H_value_6_44 h hh0 hh1
  · exact H_value_6_45 h hh0 hh1
  · exact H_value_6_46 h hh0 hh1
  · exact H_value_6_47 h hh0 hh1

theorem H_value_30_0 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 0 = (if (0 : Fin (24+24)) = 30 then d6 h else 0) + (if (0 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 0 (Corr_row_30 h 0) (Corrp_row_30 h 0) (correction_products_30 h 0)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 0 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 0).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 0 = (extra h 6 0).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_1 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 1 = (if (1 : Fin (24+24)) = 30 then d6 h else 0) + (if (1 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 1 (Corr_row_30 h 1) (Corrp_row_30 h 1) (correction_products_30 h 1)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 1 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 1).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 1 = (extra h 6 1).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_2 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 2 = (if (2 : Fin (24+24)) = 30 then d6 h else 0) + (if (2 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 2 (Corr_row_30 h 2) (Corrp_row_30 h 2) (correction_products_30 h 2)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 2 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 2).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 2 = (extra h 6 2).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_3 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 3 = (if (3 : Fin (24+24)) = 30 then d6 h else 0) + (if (3 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 3 (Corr_row_30 h 3) (Corrp_row_30 h 3) (correction_products_30 h 3)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 3 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 3).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 3 = (extra h 6 3).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_4 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 4 = (if (4 : Fin (24+24)) = 30 then d6 h else 0) + (if (4 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 4 (Corr_row_30 h 4) (Corrp_row_30 h 4) (correction_products_30 h 4)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 4 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 4).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 4 = (extra h 6 4).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_5 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 5 = (if (5 : Fin (24+24)) = 30 then d6 h else 0) + (if (5 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 5 (Corr_row_30 h 5) (Corrp_row_30 h 5) (correction_products_30 h 5)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 5 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 5).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 5 = (extra h 6 5).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_6 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 6 = (if (6 : Fin (24+24)) = 30 then d6 h else 0) + (if (6 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 6 (Corr_row_30 h 6) (Corrp_row_30 h 6) (correction_products_30 h 6)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 6 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 6).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 6 = (extra h 6 6).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_7 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 7 = (if (7 : Fin (24+24)) = 30 then d6 h else 0) + (if (7 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 7 (Corr_row_30 h 7) (Corrp_row_30 h 7) (correction_products_30 h 7)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 7 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 7).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 7 = (extra h 6 7).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_8 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 8 = (if (8 : Fin (24+24)) = 30 then d6 h else 0) + (if (8 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 8 (Corr_row_30 h 8) (Corrp_row_30 h 8) (correction_products_30 h 8)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 8 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 8).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 8 = (extra h 6 8).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_9 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 9 = (if (9 : Fin (24+24)) = 30 then d6 h else 0) + (if (9 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 9 (Corr_row_30 h 9) (Corrp_row_30 h 9) (correction_products_30 h 9)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 9 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 9).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 9 = (extra h 6 9).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_10 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 10 = (if (10 : Fin (24+24)) = 30 then d6 h else 0) + (if (10 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 10 (Corr_row_30 h 10) (Corrp_row_30 h 10) (correction_products_30 h 10)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 10 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 10).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 10 = (extra h 6 10).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_11 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 11 = (if (11 : Fin (24+24)) = 30 then d6 h else 0) + (if (11 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 11 (Corr_row_30 h 11) (Corrp_row_30 h 11) (correction_products_30 h 11)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 11 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 11).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 11 = (extra h 6 11).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_12 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 12 = (if (12 : Fin (24+24)) = 30 then d6 h else 0) + (if (12 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 12 (Corr_row_30 h 12) (Corrp_row_30 h 12) (correction_products_30 h 12)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 12 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 12).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 12 = (extra h 6 12).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_13 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 13 = (if (13 : Fin (24+24)) = 30 then d6 h else 0) + (if (13 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 13 (Corr_row_30 h 13) (Corrp_row_30 h 13) (correction_products_30 h 13)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 13 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 13).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 13 = (extra h 6 13).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_14 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 14 = (if (14 : Fin (24+24)) = 30 then d6 h else 0) + (if (14 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 14 (Corr_row_30 h 14) (Corrp_row_30 h 14) (correction_products_30 h 14)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 14 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 14).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 14 = (extra h 6 14).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_15 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 15 = (if (15 : Fin (24+24)) = 30 then d6 h else 0) + (if (15 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 15 (Corr_row_30 h 15) (Corrp_row_30 h 15) (correction_products_30 h 15)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 15 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 15).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 15 = (extra h 6 15).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_16 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 16 = (if (16 : Fin (24+24)) = 30 then d6 h else 0) + (if (16 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 16 (Corr_row_30 h 16) (Corrp_row_30 h 16) (correction_products_30 h 16)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 16 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 16).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 16 = (extra h 6 16).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_17 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 17 = (if (17 : Fin (24+24)) = 30 then d6 h else 0) + (if (17 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 17 (Corr_row_30 h 17) (Corrp_row_30 h 17) (correction_products_30 h 17)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 17 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 17).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 17 = (extra h 6 17).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_18 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 18 = (if (18 : Fin (24+24)) = 30 then d6 h else 0) + (if (18 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 18 (Corr_row_30 h 18) (Corrp_row_30 h 18) (correction_products_30 h 18)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 18 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 18).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 18 = (extra h 6 18).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_19 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 19 = (if (19 : Fin (24+24)) = 30 then d6 h else 0) + (if (19 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 19 (Corr_row_30 h 19) (Corrp_row_30 h 19) (correction_products_30 h 19)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 19 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 19).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 19 = (extra h 6 19).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_20 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 20 = (if (20 : Fin (24+24)) = 30 then d6 h else 0) + (if (20 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 20 (Corr_row_30 h 20) (Corrp_row_30 h 20) (correction_products_30 h 20)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 20 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 20).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 20 = (extra h 6 20).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_21 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 21 = (if (21 : Fin (24+24)) = 30 then d6 h else 0) + (if (21 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 21 (Corr_row_30 h 21) (Corrp_row_30 h 21) (correction_products_30 h 21)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 21 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 21).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 21 = (extra h 6 21).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_22 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 22 = (if (22 : Fin (24+24)) = 30 then d6 h else 0) + (if (22 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 22 (Corr_row_30 h 22) (Corrp_row_30 h 22) (correction_products_30 h 22)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 22 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 22).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 22 = (extra h 6 22).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_23 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 23 = (if (23 : Fin (24+24)) = 30 then d6 h else 0) + (if (23 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 23 (Corr_row_30 h 23) (Corrp_row_30 h 23) (correction_products_30 h 23)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 23 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 23).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 23 = (extra h 6 23).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_24 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 24 = (if (24 : Fin (24+24)) = 30 then d6 h else 0) + (if (24 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 24 (Corr_row_30 h 24) (Corrp_row_30 h 24) (correction_products_30 h 24)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 24 = ZPN209.litN h (s h) 6 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 0).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 24 = (extra h 6 0).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_25 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 25 = (if (25 : Fin (24+24)) = 30 then d6 h else 0) + (if (25 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 25 (Corr_row_30 h 25) (Corrp_row_30 h 25) (correction_products_30 h 25)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 25 = ZPN209.litN h (s h) 6 1 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 1).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 25 = (extra h 6 1).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_26 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 26 = (if (26 : Fin (24+24)) = 30 then d6 h else 0) + (if (26 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 26 (Corr_row_30 h 26) (Corrp_row_30 h 26) (correction_products_30 h 26)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 26 = ZPN209.litN h (s h) 6 2 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 2).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 26 = (extra h 6 2).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_27 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 27 = (if (27 : Fin (24+24)) = 30 then d6 h else 0) + (if (27 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 27 (Corr_row_30 h 27) (Corrp_row_30 h 27) (correction_products_30 h 27)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 27 = ZPN209.litN h (s h) 6 3 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 3).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 27 = (extra h 6 3).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_28 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 28 = (if (28 : Fin (24+24)) = 30 then d6 h else 0) + (if (28 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 28 (Corr_row_30 h 28) (Corrp_row_30 h 28) (correction_products_30 h 28)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 28 = ZPN209.litN h (s h) 6 4 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 4).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 28 = (extra h 6 4).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_29 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 29 = (if (29 : Fin (24+24)) = 30 then d6 h else 0) + (if (29 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 29 (Corr_row_30 h 29) (Corrp_row_30 h 29) (correction_products_30 h 29)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 29 = ZPN209.litN h (s h) 6 5 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 5).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 29 = (extra h 6 5).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_30 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 30 = (if (30 : Fin (24+24)) = 30 then d6 h else 0) + (if (30 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 30 (Corr_row_30 h 30) (Corrp_row_30 h 30) (correction_products_30 h 30)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 30 = ZPN209.litN h (s h) 6 6 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 6).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 30 = (extra h 6 6).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_31 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 31 = (if (31 : Fin (24+24)) = 30 then d6 h else 0) + (if (31 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 31 (Corr_row_30 h 31) (Corrp_row_30 h 31) (correction_products_30 h 31)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 31 = ZPN209.litN h (s h) 6 7 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 7).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 31 = (extra h 6 7).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_32 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 32 = (if (32 : Fin (24+24)) = 30 then d6 h else 0) + (if (32 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 32 (Corr_row_30 h 32) (Corrp_row_30 h 32) (correction_products_30 h 32)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 32 = ZPN209.litN h (s h) 6 8 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 8).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 32 = (extra h 6 8).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_33 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 33 = (if (33 : Fin (24+24)) = 30 then d6 h else 0) + (if (33 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 33 (Corr_row_30 h 33) (Corrp_row_30 h 33) (correction_products_30 h 33)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 33 = ZPN209.litN h (s h) 6 9 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 9).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 33 = (extra h 6 9).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_34 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 34 = (if (34 : Fin (24+24)) = 30 then d6 h else 0) + (if (34 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 34 (Corr_row_30 h 34) (Corrp_row_30 h 34) (correction_products_30 h 34)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 34 = ZPN209.litN h (s h) 6 10 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 10).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 34 = (extra h 6 10).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_35 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 35 = (if (35 : Fin (24+24)) = 30 then d6 h else 0) + (if (35 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 35 (Corr_row_30 h 35) (Corrp_row_30 h 35) (correction_products_30 h 35)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 35 = ZPN209.litN h (s h) 6 11 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 11).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 35 = (extra h 6 11).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_36 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 36 = (if (36 : Fin (24+24)) = 30 then d6 h else 0) + (if (36 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 36 (Corr_row_30 h 36) (Corrp_row_30 h 36) (correction_products_30 h 36)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 36 = ZPN209.litN h (s h) 6 12 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 12).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 36 = (extra h 6 12).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_37 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 37 = (if (37 : Fin (24+24)) = 30 then d6 h else 0) + (if (37 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 37 (Corr_row_30 h 37) (Corrp_row_30 h 37) (correction_products_30 h 37)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 37 = ZPN209.litN h (s h) 6 13 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 13).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 37 = (extra h 6 13).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_38 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 38 = (if (38 : Fin (24+24)) = 30 then d6 h else 0) + (if (38 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 38 (Corr_row_30 h 38) (Corrp_row_30 h 38) (correction_products_30 h 38)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 38 = ZPN209.litN h (s h) 6 14 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 14).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 38 = (extra h 6 14).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_39 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 39 = (if (39 : Fin (24+24)) = 30 then d6 h else 0) + (if (39 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 39 (Corr_row_30 h 39) (Corrp_row_30 h 39) (correction_products_30 h 39)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 39 = ZPN209.litN h (s h) 6 15 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 15).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 39 = (extra h 6 15).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_40 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 40 = (if (40 : Fin (24+24)) = 30 then d6 h else 0) + (if (40 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 40 (Corr_row_30 h 40) (Corrp_row_30 h 40) (correction_products_30 h 40)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 40 = ZPN209.litN h (s h) 6 16 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 16).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 40 = (extra h 6 16).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_41 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 41 = (if (41 : Fin (24+24)) = 30 then d6 h else 0) + (if (41 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 41 (Corr_row_30 h 41) (Corrp_row_30 h 41) (correction_products_30 h 41)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 41 = ZPN209.litN h (s h) 6 17 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 17).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 41 = (extra h 6 17).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_42 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 42 = (if (42 : Fin (24+24)) = 30 then d6 h else 0) + (if (42 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 42 (Corr_row_30 h 42) (Corrp_row_30 h 42) (correction_products_30 h 42)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 42 = ZPN209.litN h (s h) 6 18 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 18).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 42 = (extra h 6 18).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_43 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 43 = (if (43 : Fin (24+24)) = 30 then d6 h else 0) + (if (43 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 43 (Corr_row_30 h 43) (Corrp_row_30 h 43) (correction_products_30 h 43)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 43 = ZPN209.litN h (s h) 6 19 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 19).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 43 = (extra h 6 19).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_44 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 44 = (if (44 : Fin (24+24)) = 30 then d6 h else 0) + (if (44 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 44 (Corr_row_30 h 44) (Corrp_row_30 h 44) (correction_products_30 h 44)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 44 = ZPN209.litN h (s h) 6 20 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 20).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 44 = (extra h 6 20).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_45 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 45 = (if (45 : Fin (24+24)) = 30 then d6 h else 0) + (if (45 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 45 (Corr_row_30 h 45) (Corrp_row_30 h 45) (correction_products_30 h 45)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 45 = ZPN209.litN h (s h) 6 21 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 21).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 45 = (extra h 6 21).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_46 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 46 = (if (46 : Fin (24+24)) = 30 then d6 h else 0) + (if (46 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 46 (Corr_row_30 h 46) (Corrp_row_30 h 46) (correction_products_30 h 46)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 46 = ZPN209.litN h (s h) 6 22 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 22).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 46 = (extra h 6 22).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_30_47 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 30 47 = (if (47 : Fin (24+24)) = 30 then d6 h else 0) + (if (47 : Fin (24+24)) = 21 then -4 * α else 0) := by
  rw [H_entry h hh0 hh1 30 47 (Corr_row_30 h 47) (Corrp_row_30 h 47) (correction_products_30 h 47)]
  rw [mode_square_row_30, lambda_row_30]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 30 47 = ZPN209.litN h (s h) 6 23 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 6 23).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 30 47 = (extra h 6 23).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_6, GL_entry_6, LL_entry_6, L_row_6, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_row_30 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (j : Fin (24+24)) : H h 30 j = (if j = 30 then d6 h else 0) + (if j = 21 then -4 * α else 0) := by
  fin_cases j
  · exact H_value_30_0 h hh0 hh1
  · exact H_value_30_1 h hh0 hh1
  · exact H_value_30_2 h hh0 hh1
  · exact H_value_30_3 h hh0 hh1
  · exact H_value_30_4 h hh0 hh1
  · exact H_value_30_5 h hh0 hh1
  · exact H_value_30_6 h hh0 hh1
  · exact H_value_30_7 h hh0 hh1
  · exact H_value_30_8 h hh0 hh1
  · exact H_value_30_9 h hh0 hh1
  · exact H_value_30_10 h hh0 hh1
  · exact H_value_30_11 h hh0 hh1
  · exact H_value_30_12 h hh0 hh1
  · exact H_value_30_13 h hh0 hh1
  · exact H_value_30_14 h hh0 hh1
  · exact H_value_30_15 h hh0 hh1
  · exact H_value_30_16 h hh0 hh1
  · exact H_value_30_17 h hh0 hh1
  · exact H_value_30_18 h hh0 hh1
  · exact H_value_30_19 h hh0 hh1
  · exact H_value_30_20 h hh0 hh1
  · exact H_value_30_21 h hh0 hh1
  · exact H_value_30_22 h hh0 hh1
  · exact H_value_30_23 h hh0 hh1
  · exact H_value_30_24 h hh0 hh1
  · exact H_value_30_25 h hh0 hh1
  · exact H_value_30_26 h hh0 hh1
  · exact H_value_30_27 h hh0 hh1
  · exact H_value_30_28 h hh0 hh1
  · exact H_value_30_29 h hh0 hh1
  · exact H_value_30_30 h hh0 hh1
  · exact H_value_30_31 h hh0 hh1
  · exact H_value_30_32 h hh0 hh1
  · exact H_value_30_33 h hh0 hh1
  · exact H_value_30_34 h hh0 hh1
  · exact H_value_30_35 h hh0 hh1
  · exact H_value_30_36 h hh0 hh1
  · exact H_value_30_37 h hh0 hh1
  · exact H_value_30_38 h hh0 hh1
  · exact H_value_30_39 h hh0 hh1
  · exact H_value_30_40 h hh0 hh1
  · exact H_value_30_41 h hh0 hh1
  · exact H_value_30_42 h hh0 hh1
  · exact H_value_30_43 h hh0 hh1
  · exact H_value_30_44 h hh0 hh1
  · exact H_value_30_45 h hh0 hh1
  · exact H_value_30_46 h hh0 hh1
  · exact H_value_30_47 h hh0 hh1

theorem physical_6_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 0 = μ z * H (2*z/(1+z^2)) 6 0 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_0, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 1 = μ z * H (2*z/(1+z^2)) 6 1 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_1, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 2 = μ z * H (2*z/(1+z^2)) 6 2 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_2, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 3 = μ z * H (2*z/(1+z^2)) 6 3 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_3, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 4 = μ z * H (2*z/(1+z^2)) 6 4 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_4, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 5 = μ z * H (2*z/(1+z^2)) 6 5 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_5, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 6 = μ z * H (2*z/(1+z^2)) 6 6 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_6, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]
  exact scalar_6_6 z hz0 hz1

theorem physical_6_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 7 = μ z * H (2*z/(1+z^2)) 6 7 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_7, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 8 = μ z * H (2*z/(1+z^2)) 6 8 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_8, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 9 = μ z * H (2*z/(1+z^2)) 6 9 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_9, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 10 = μ z * H (2*z/(1+z^2)) 6 10 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_10, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 11 = μ z * H (2*z/(1+z^2)) 6 11 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_11, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 12 = μ z * H (2*z/(1+z^2)) 6 12 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_12, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 13 = μ z * H (2*z/(1+z^2)) 6 13 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_13, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 14 = μ z * H (2*z/(1+z^2)) 6 14 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_14, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 15 = μ z * H (2*z/(1+z^2)) 6 15 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_15, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 16 = μ z * H (2*z/(1+z^2)) 6 16 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_16, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 17 = μ z * H (2*z/(1+z^2)) 6 17 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_17, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 18 = μ z * H (2*z/(1+z^2)) 6 18 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_18, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 19 = μ z * H (2*z/(1+z^2)) 6 19 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_19, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 20 = μ z * H (2*z/(1+z^2)) 6 20 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_20, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 21 = μ z * H (2*z/(1+z^2)) 6 21 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_21, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 22 = μ z * H (2*z/(1+z^2)) 6 22 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_22, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 23 = μ z * H (2*z/(1+z^2)) 6 23 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_23, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 24 = μ z * H (2*z/(1+z^2)) 6 24 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_24, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 25 = μ z * H (2*z/(1+z^2)) 6 25 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_25, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 26 = μ z * H (2*z/(1+z^2)) 6 26 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_26, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 27 = μ z * H (2*z/(1+z^2)) 6 27 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_27, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 28 = μ z * H (2*z/(1+z^2)) 6 28 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_28, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 29 = μ z * H (2*z/(1+z^2)) 6 29 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_29, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 30 = μ z * H (2*z/(1+z^2)) 6 30 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_30, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 31 = μ z * H (2*z/(1+z^2)) 6 31 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_31, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 32 = μ z * H (2*z/(1+z^2)) 6 32 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_32, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 33 = μ z * H (2*z/(1+z^2)) 6 33 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_33, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 34 = μ z * H (2*z/(1+z^2)) 6 34 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_34, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 35 = μ z * H (2*z/(1+z^2)) 6 35 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_35, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 36 = μ z * H (2*z/(1+z^2)) 6 36 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_36, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 37 = μ z * H (2*z/(1+z^2)) 6 37 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_37, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 38 = μ z * H (2*z/(1+z^2)) 6 38 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_38, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 39 = μ z * H (2*z/(1+z^2)) 6 39 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_39, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 40 = μ z * H (2*z/(1+z^2)) 6 40 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_40, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 41 = μ z * H (2*z/(1+z^2)) 6 41 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_41, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 42 = μ z * H (2*z/(1+z^2)) 6 42 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_42, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 43 = μ z * H (2*z/(1+z^2)) 6 43 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_43, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 44 = μ z * H (2*z/(1+z^2)) 6 44 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_44, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 45 = μ z * H (2*z/(1+z^2)) 6 45 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_45, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]
  exact scalar_6_45 z hz0 hz1

theorem physical_6_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 46 = μ z * H (2*z/(1+z^2)) 6 46 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_46, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_6_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 6 47 = μ z * H (2*z/(1+z^2)) 6 47 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_6_47, H_row_6 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 0 = μ z * H (2*z/(1+z^2)) 30 0 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_0, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 1 = μ z * H (2*z/(1+z^2)) 30 1 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_1, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 2 = μ z * H (2*z/(1+z^2)) 30 2 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_2, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 3 = μ z * H (2*z/(1+z^2)) 30 3 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_3, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 4 = μ z * H (2*z/(1+z^2)) 30 4 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_4, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 5 = μ z * H (2*z/(1+z^2)) 30 5 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_5, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 6 = μ z * H (2*z/(1+z^2)) 30 6 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_6, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 7 = μ z * H (2*z/(1+z^2)) 30 7 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_7, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 8 = μ z * H (2*z/(1+z^2)) 30 8 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_8, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 9 = μ z * H (2*z/(1+z^2)) 30 9 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_9, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 10 = μ z * H (2*z/(1+z^2)) 30 10 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_10, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 11 = μ z * H (2*z/(1+z^2)) 30 11 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_11, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 12 = μ z * H (2*z/(1+z^2)) 30 12 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_12, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 13 = μ z * H (2*z/(1+z^2)) 30 13 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_13, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 14 = μ z * H (2*z/(1+z^2)) 30 14 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_14, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 15 = μ z * H (2*z/(1+z^2)) 30 15 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_15, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 16 = μ z * H (2*z/(1+z^2)) 30 16 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_16, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 17 = μ z * H (2*z/(1+z^2)) 30 17 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_17, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 18 = μ z * H (2*z/(1+z^2)) 30 18 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_18, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 19 = μ z * H (2*z/(1+z^2)) 30 19 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_19, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 20 = μ z * H (2*z/(1+z^2)) 30 20 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_20, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 21 = μ z * H (2*z/(1+z^2)) 30 21 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_21, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]
  exact scalar_30_21 z hz0 hz1

theorem physical_30_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 22 = μ z * H (2*z/(1+z^2)) 30 22 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_22, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 23 = μ z * H (2*z/(1+z^2)) 30 23 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_23, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 24 = μ z * H (2*z/(1+z^2)) 30 24 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_24, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 25 = μ z * H (2*z/(1+z^2)) 30 25 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_25, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 26 = μ z * H (2*z/(1+z^2)) 30 26 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_26, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 27 = μ z * H (2*z/(1+z^2)) 30 27 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_27, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 28 = μ z * H (2*z/(1+z^2)) 30 28 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_28, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 29 = μ z * H (2*z/(1+z^2)) 30 29 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_29, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 30 = μ z * H (2*z/(1+z^2)) 30 30 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_30, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]
  exact scalar_30_30 z hz0 hz1

theorem physical_30_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 31 = μ z * H (2*z/(1+z^2)) 30 31 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_31, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 32 = μ z * H (2*z/(1+z^2)) 30 32 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_32, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 33 = μ z * H (2*z/(1+z^2)) 30 33 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_33, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 34 = μ z * H (2*z/(1+z^2)) 30 34 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_34, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 35 = μ z * H (2*z/(1+z^2)) 30 35 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_35, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 36 = μ z * H (2*z/(1+z^2)) 30 36 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_36, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 37 = μ z * H (2*z/(1+z^2)) 30 37 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_37, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 38 = μ z * H (2*z/(1+z^2)) 30 38 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_38, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 39 = μ z * H (2*z/(1+z^2)) 30 39 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_39, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 40 = μ z * H (2*z/(1+z^2)) 30 40 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_40, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 41 = μ z * H (2*z/(1+z^2)) 30 41 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_41, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 42 = μ z * H (2*z/(1+z^2)) 30 42 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_42, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 43 = μ z * H (2*z/(1+z^2)) 30 43 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_43, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 44 = μ z * H (2*z/(1+z^2)) 30 44 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_44, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 45 = μ z * H (2*z/(1+z^2)) 30 45 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_45, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 46 = μ z * H (2*z/(1+z^2)) 30 46 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_46, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_30_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 30 47 = μ z * H (2*z/(1+z^2)) 30 47 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_30_47, H_row_30 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem literal_unit557_row_06
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 6 ∨ i.val = 30) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let raw : Fin 8 → List (List (List ℚ)) := ![[
      [
        [(-25061/1000000), (27071/250000), (-22527/200000), (22527/200000), (25061/1000000), (-22527/200000), (-22527/200000), (27071/250000)],
        [(27071/250000), (134731/500000), (-25911/1000000), (25911/1000000), (-27071/250000), (-25911/1000000), (-25911/1000000), (134731/500000)],
        [(-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000), (22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000)],
        [(22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000), (-22527/200000), (9411/1000000), (9411/1000000), (25911/1000000)],
        [(25061/1000000), (-27071/250000), (22527/200000), (-22527/200000), (-25061/1000000), (22527/200000), (22527/200000), (-27071/250000)],
        [(-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000), (22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000)],
        [(-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000), (22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000)],
        [(27071/250000), (134731/500000), (-25911/1000000), (25911/1000000), (-27071/250000), (-25911/1000000), (-25911/1000000), (134731/500000)]
      ],
      [
        [(59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500), (-59509/1000000), (4213/62500), (4213/62500), (-214281/1000000)],
        [(-214281/1000000), (486087/1000000), (-48017/200000), (48017/200000), (214281/1000000), (-48017/200000), (-48017/200000), (486087/1000000)],
        [(4213/62500), (-48017/200000), (26939/200000), (-26939/200000), (-4213/62500), (26939/200000), (26939/200000), (-48017/200000)],
        [(-4213/62500), (48017/200000), (-26939/200000), (26939/200000), (4213/62500), (-26939/200000), (-26939/200000), (48017/200000)],
        [(-59509/1000000), (214281/1000000), (-4213/62500), (4213/62500), (59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000)],
        [(4213/62500), (-48017/200000), (26939/200000), (-26939/200000), (-4213/62500), (26939/200000), (26939/200000), (-48017/200000)],
        [(4213/62500), (-48017/200000), (26939/200000), (-26939/200000), (-4213/62500), (26939/200000), (26939/200000), (-48017/200000)],
        [(-214281/1000000), (486087/1000000), (-48017/200000), (48017/200000), (214281/1000000), (-48017/200000), (-48017/200000), (486087/1000000)]
      ],
      [
        [(26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000), (-26619/1000000), (5047/500000), (5047/500000), (-33713/1000000)],
        [(-33713/1000000), (-431311/500000), (58747/125000), (-58747/125000), (33713/1000000), (58747/125000), (58747/125000), (-431311/500000)],
        [(5047/500000), (58747/125000), (-246317/1000000), (246317/1000000), (-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000)],
        [(-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000), (5047/500000), (246317/1000000), (246317/1000000), (-58747/125000)],
        [(-26619/1000000), (33713/1000000), (-5047/500000), (5047/500000), (26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000)],
        [(5047/500000), (58747/125000), (-246317/1000000), (246317/1000000), (-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000)],
        [(5047/500000), (58747/125000), (-246317/1000000), (246317/1000000), (-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000)],
        [(-33713/1000000), (-431311/500000), (58747/125000), (-58747/125000), (33713/1000000), (58747/125000), (58747/125000), (-431311/500000)]
      ],
      [
        [(12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000), (-12507/1000000), (44533/1000000), (44533/1000000), (-59857/1000000)],
        [(-59857/1000000), (792249/1000000), (-79573/200000), (79573/200000), (59857/1000000), (-79573/200000), (-79573/200000), (792249/1000000)],
        [(44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000), (-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000)],
        [(-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000), (44533/1000000), (-205049/1000000), (-205049/1000000), (79573/200000)],
        [(-12507/1000000), (59857/1000000), (-44533/1000000), (44533/1000000), (12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000)],
        [(44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000), (-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000)],
        [(44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000), (-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000)],
        [(-59857/1000000), (792249/1000000), (-79573/200000), (79573/200000), (59857/1000000), (-79573/200000), (-79573/200000), (792249/1000000)]
      ],
      [
        [(-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000), (1167/250000), (-16459/1000000), (-16459/1000000), (72843/1000000)],
        [(72843/1000000), (-112287/200000), (138297/500000), (-138297/500000), (-72843/1000000), (138297/500000), (138297/500000), (-112287/200000)],
        [(-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000), (16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000)],
        [(16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000), (-16459/1000000), (130493/1000000), (130493/1000000), (-138297/500000)],
        [(1167/250000), (-72843/1000000), (16459/1000000), (-16459/1000000), (-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000)],
        [(-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000), (16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000)],
        [(-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000), (16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000)],
        [(72843/1000000), (-112287/200000), (138297/500000), (-138297/500000), (-72843/1000000), (138297/500000), (138297/500000), (-112287/200000)]
      ],
      [
        [(-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000), (3943/1000000), (5393/1000000), (5393/1000000), (2577/100000)],
        [(2577/100000), (1419/6250), (-97863/1000000), (97863/1000000), (-2577/100000), (-97863/1000000), (-97863/1000000), (1419/6250)],
        [(5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000), (-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000)],
        [(-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000), (5393/1000000), (-5019/125000), (-5019/125000), (97863/1000000)],
        [(3943/1000000), (-2577/100000), (-5393/1000000), (5393/1000000), (-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000)],
        [(5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000), (-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000)],
        [(5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000), (-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000)],
        [(2577/100000), (1419/6250), (-97863/1000000), (97863/1000000), (-2577/100000), (-97863/1000000), (-97863/1000000), (1419/6250)]
      ],
      [
        [(-98/15625), (48439/1000000), (-863/125000), (863/125000), (98/15625), (-863/125000), (-863/125000), (48439/1000000)],
        [(48439/1000000), (-11751/100000), (932/15625), (-932/15625), (-48439/1000000), (932/15625), (932/15625), (-11751/100000)],
        [(-863/125000), (932/15625), (-45601/1000000), (45601/1000000), (863/125000), (-45601/1000000), (-45601/1000000), (932/15625)],
        [(863/125000), (-932/15625), (45601/1000000), (-45601/1000000), (-863/125000), (45601/1000000), (45601/1000000), (-932/15625)],
        [(98/15625), (-48439/1000000), (863/125000), (-863/125000), (-98/15625), (863/125000), (863/125000), (-48439/1000000)],
        [(-863/125000), (932/15625), (-45601/1000000), (45601/1000000), (863/125000), (-45601/1000000), (-45601/1000000), (932/15625)],
        [(-863/125000), (932/15625), (-45601/1000000), (45601/1000000), (863/125000), (-45601/1000000), (-45601/1000000), (932/15625)],
        [(48439/1000000), (-11751/100000), (932/15625), (-932/15625), (-48439/1000000), (932/15625), (932/15625), (-11751/100000)]
      ],
      [
        [(-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000), (1241/250000), (1451/1000000), (1451/1000000), (30411/1000000)],
        [(30411/1000000), (18111/250000), (-29149/500000), (29149/500000), (-30411/1000000), (-29149/500000), (-29149/500000), (18111/250000)],
        [(1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000), (-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000)],
        [(-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000), (1451/1000000), (-5313/1000000), (-5313/1000000), (29149/500000)],
        [(1241/250000), (-30411/1000000), (-1451/1000000), (1451/1000000), (-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000)],
        [(1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000), (-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000)],
        [(1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000), (-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000)],
        [(30411/1000000), (18111/250000), (-29149/500000), (29149/500000), (-30411/1000000), (-29149/500000), (-29149/500000), (18111/250000)]
      ]
    ],
    [
      [
        [(3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000), (3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000)],
        [(3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000), (3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000)],
        [(-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000)],
        [(8809/500000), (8809/500000), (-20653/500000), (5487/62500), (20653/500000), (8809/500000), (-8809/500000), (-20653/500000), (-5487/62500), (-20653/500000)],
        [(4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000), (4141/500000), (-4141/500000), (-4859/250000), (-20653/500000), (-4859/250000)],
        [(3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000), (3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000)],
        [(-3493/1000000), (-3493/1000000), (4141/500000), (-8809/500000), (-4141/500000), (-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000)],
        [(-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000)],
        [(-8809/500000), (-8809/500000), (20653/500000), (-5487/62500), (-20653/500000), (-8809/500000), (8809/500000), (20653/500000), (5487/62500), (20653/500000)],
        [(-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000)]
      ],
      [
        [(19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000)],
        [(7391/1000000), (7391/1000000), (-21171/1000000), (1803/40000), (21171/1000000), (7391/1000000), (-7391/1000000), (-21171/1000000), (-1803/40000), (-21171/1000000)],
        [(3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (-3469/1000000), (-1243/125000), (-21171/1000000), (-1243/125000)],
        [(19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(-19/15625), (-19/15625), (3469/1000000), (-7391/1000000), (-3469/1000000), (-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000)],
        [(-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000)],
        [(-7391/1000000), (-7391/1000000), (21171/1000000), (-1803/40000), (-21171/1000000), (-7391/1000000), (7391/1000000), (21171/1000000), (1803/40000), (21171/1000000)],
        [(-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000)]
      ],
      [
        [(-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000)],
        [(-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000)],
        [(303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000), (303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000)],
        [(-3223/1000000), (-3223/1000000), (9099/1000000), (-19337/1000000), (-9099/1000000), (-3223/1000000), (3223/1000000), (9099/1000000), (19337/1000000), (9099/1000000)],
        [(-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (303/200000), (2141/500000), (9099/1000000), (2141/500000)],
        [(-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000)],
        [(541/1000000), (541/1000000), (-303/200000), (3223/1000000), (303/200000), (541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000)],
        [(303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000), (303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000)],
        [(3223/1000000), (3223/1000000), (-9099/1000000), (19337/1000000), (9099/1000000), (3223/1000000), (-3223/1000000), (-9099/1000000), (-19337/1000000), (-9099/1000000)],
        [(303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000), (303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000)]
      ],
      [
        [(79/500000), (79/500000), (-7/15625), (19/20000), (7/15625), (79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625)],
        [(79/500000), (79/500000), (-7/15625), (19/20000), (7/15625), (79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625)],
        [(-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000), (-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000)],
        [(19/20000), (19/20000), (-2707/1000000), (359/62500), (2707/1000000), (19/20000), (-19/20000), (-2707/1000000), (-359/62500), (-2707/1000000)],
        [(7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000), (7/15625), (-7/15625), (-319/250000), (-2707/1000000), (-319/250000)],
        [(79/500000), (79/500000), (-7/15625), (19/20000), (7/15625), (79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625)],
        [(-79/500000), (-79/500000), (7/15625), (-19/20000), (-7/15625), (-79/500000), (79/500000), (7/15625), (19/20000), (7/15625)],
        [(-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000), (-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000)],
        [(-19/20000), (-19/20000), (2707/1000000), (-359/62500), (-2707/1000000), (-19/20000), (19/20000), (2707/1000000), (359/62500), (2707/1000000)],
        [(-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000), (-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000)]
      ],
      [
        [(-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000), (-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000)],
        [(-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000), (-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000)],
        [(59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000), (59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000)],
        [(-1/4000), (-1/4000), (361/500000), (-1529/1000000), (-361/500000), (-1/4000), (1/4000), (361/500000), (1529/1000000), (361/500000)],
        [(-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000), (-59/500000), (59/500000), (341/1000000), (361/500000), (341/1000000)],
        [(-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000), (-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000)],
        [(41/1000000), (41/1000000), (-59/500000), (1/4000), (59/500000), (41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000)],
        [(59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000), (59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000)],
        [(1/4000), (1/4000), (-361/500000), (1529/1000000), (361/500000), (1/4000), (-1/4000), (-361/500000), (-1529/1000000), (-361/500000)],
        [(59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000), (59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000)]
      ],
      [
        [(1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000), (1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000)],
        [(1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000), (1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000)],
        [(-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000), (-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000)],
        [(63/1000000), (63/1000000), (-37/200000), (39/100000), (37/200000), (63/1000000), (-63/1000000), (-37/200000), (-39/100000), (-37/200000)],
        [(3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000), (3/100000), (-3/100000), (-87/1000000), (-37/200000), (-87/1000000)],
        [(1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000), (1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000)],
        [(-1/100000), (-1/100000), (3/100000), (-63/1000000), (-3/100000), (-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000)],
        [(-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000), (-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000)],
        [(-63/1000000), (-63/1000000), (37/200000), (-39/100000), (-37/200000), (-63/1000000), (63/1000000), (37/200000), (39/100000), (37/200000)],
        [(-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000), (-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000)]
      ],
      [
        [(-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000)],
        [(-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000)],
        [(7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000), (7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000)],
        [(-1/62500), (-1/62500), (23/500000), (-49/500000), (-23/500000), (-1/62500), (1/62500), (23/500000), (49/500000), (23/500000)],
        [(-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000), (-7/1000000), (7/1000000), (11/500000), (23/500000), (11/500000)],
        [(-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000)],
        [(3/1000000), (3/1000000), (-7/1000000), (1/62500), (7/1000000), (3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000)],
        [(7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000), (7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000)],
        [(1/62500), (1/62500), (-23/500000), (49/500000), (23/500000), (1/62500), (-1/62500), (-23/500000), (-49/500000), (-23/500000)],
        [(7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000), (7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000)]
      ],
      [
        [(1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000), (1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000)],
        [(1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000), (1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000)],
        [(-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000), (-1/500000), (1/500000), (3/500000), (3/250000), (3/500000)],
        [(1/250000), (1/250000), (-3/250000), (3/125000), (3/250000), (1/250000), (-1/250000), (-3/250000), (-3/125000), (-3/250000)],
        [(1/500000), (1/500000), (-3/500000), (3/250000), (3/500000), (1/500000), (-1/500000), (-3/500000), (-3/250000), (-3/500000)],
        [(1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000), (1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000)],
        [(-1/1000000), (-1/1000000), (1/500000), (-1/250000), (-1/500000), (-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000)],
        [(-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000), (-1/500000), (1/500000), (3/500000), (3/250000), (3/500000)],
        [(-1/250000), (-1/250000), (3/250000), (-3/125000), (-3/250000), (-1/250000), (1/250000), (3/250000), (3/125000), (3/250000)],
        [(-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000), (-1/500000), (1/500000), (3/500000), (3/250000), (3/500000)]
      ]
    ],
    [
      [
        [(3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000), (-3493/1000000), (-3493/1000000), (4141/500000), (-8809/500000), (-4141/500000)],
        [(-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000), (3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000)],
        [(-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000), (4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000)],
        [(-8809/500000), (8809/500000), (20653/500000), (5487/62500), (20653/500000), (8809/500000), (8809/500000), (-20653/500000), (5487/62500), (20653/500000)],
        [(-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000), (4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000)],
        [(-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000), (3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000)],
        [(-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000), (3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000)],
        [(4141/500000), (-4141/500000), (-4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000)],
        [(-8809/500000), (8809/500000), (20653/500000), (5487/62500), (20653/500000), (8809/500000), (8809/500000), (-20653/500000), (5487/62500), (20653/500000)],
        [(-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000), (4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000)]
      ],
      [
        [(19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000), (-19/15625), (-19/15625), (3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000)],
        [(-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000)],
        [(-7391/1000000), (7391/1000000), (21171/1000000), (1803/40000), (21171/1000000), (7391/1000000), (7391/1000000), (-21171/1000000), (1803/40000), (21171/1000000)],
        [(-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000)],
        [(-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000)],
        [(-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000)],
        [(3469/1000000), (-3469/1000000), (-1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000)],
        [(-7391/1000000), (7391/1000000), (21171/1000000), (1803/40000), (21171/1000000), (7391/1000000), (7391/1000000), (-21171/1000000), (1803/40000), (21171/1000000)],
        [(-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000)]
      ],
      [
        [(-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000), (541/1000000), (541/1000000), (-303/200000), (3223/1000000), (303/200000)],
        [(541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000)],
        [(303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000)],
        [(3223/1000000), (-3223/1000000), (-9099/1000000), (-19337/1000000), (-9099/1000000), (-3223/1000000), (-3223/1000000), (9099/1000000), (-19337/1000000), (-9099/1000000)],
        [(303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000)],
        [(541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000)],
        [(541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000)],
        [(-303/200000), (303/200000), (2141/500000), (9099/1000000), (2141/500000), (303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000)],
        [(3223/1000000), (-3223/1000000), (-9099/1000000), (-19337/1000000), (-9099/1000000), (-3223/1000000), (-3223/1000000), (9099/1000000), (-19337/1000000), (-9099/1000000)],
        [(303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000)]
      ],
      [
        [(79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625), (-79/500000), (-79/500000), (7/15625), (-19/20000), (-7/15625)],
        [(-79/500000), (79/500000), (7/15625), (19/20000), (7/15625), (79/500000), (79/500000), (-7/15625), (19/20000), (7/15625)],
        [(-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000), (7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000)],
        [(-19/20000), (19/20000), (2707/1000000), (359/62500), (2707/1000000), (19/20000), (19/20000), (-2707/1000000), (359/62500), (2707/1000000)],
        [(-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000), (7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000)],
        [(-79/500000), (79/500000), (7/15625), (19/20000), (7/15625), (79/500000), (79/500000), (-7/15625), (19/20000), (7/15625)],
        [(-79/500000), (79/500000), (7/15625), (19/20000), (7/15625), (79/500000), (79/500000), (-7/15625), (19/20000), (7/15625)],
        [(7/15625), (-7/15625), (-319/250000), (-2707/1000000), (-319/250000), (-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000)],
        [(-19/20000), (19/20000), (2707/1000000), (359/62500), (2707/1000000), (19/20000), (19/20000), (-2707/1000000), (359/62500), (2707/1000000)],
        [(-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000), (7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000)]
      ],
      [
        [(-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000), (41/1000000), (41/1000000), (-59/500000), (1/4000), (59/500000)],
        [(41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000), (-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000)],
        [(59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000), (-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000)],
        [(1/4000), (-1/4000), (-361/500000), (-1529/1000000), (-361/500000), (-1/4000), (-1/4000), (361/500000), (-1529/1000000), (-361/500000)],
        [(59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000), (-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000)],
        [(41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000), (-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000)],
        [(41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000), (-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000)],
        [(-59/500000), (59/500000), (341/1000000), (361/500000), (341/1000000), (59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000)],
        [(1/4000), (-1/4000), (-361/500000), (-1529/1000000), (-361/500000), (-1/4000), (-1/4000), (361/500000), (-1529/1000000), (-361/500000)],
        [(59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000), (-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000)]
      ],
      [
        [(1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000), (-1/100000), (-1/100000), (3/100000), (-63/1000000), (-3/100000)],
        [(-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000), (1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000)],
        [(-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000), (3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000)],
        [(-63/1000000), (63/1000000), (37/200000), (39/100000), (37/200000), (63/1000000), (63/1000000), (-37/200000), (39/100000), (37/200000)],
        [(-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000), (3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000)],
        [(-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000), (1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000)],
        [(-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000), (1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000)],
        [(3/100000), (-3/100000), (-87/1000000), (-37/200000), (-87/1000000), (-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000)],
        [(-63/1000000), (63/1000000), (37/200000), (39/100000), (37/200000), (63/1000000), (63/1000000), (-37/200000), (39/100000), (37/200000)],
        [(-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000), (3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000)]
      ],
      [
        [(-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000), (3/1000000), (3/1000000), (-7/1000000), (1/62500), (7/1000000)],
        [(3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000)],
        [(7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000), (-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000)],
        [(1/62500), (-1/62500), (-23/500000), (-49/500000), (-23/500000), (-1/62500), (-1/62500), (23/500000), (-49/500000), (-23/500000)],
        [(7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000), (-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000)],
        [(3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000)],
        [(3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000)],
        [(-7/1000000), (7/1000000), (11/500000), (23/500000), (11/500000), (7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000)],
        [(1/62500), (-1/62500), (-23/500000), (-49/500000), (-23/500000), (-1/62500), (-1/62500), (23/500000), (-49/500000), (-23/500000)],
        [(7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000), (-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000)]
      ],
      [
        [(1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000), (-1/1000000), (-1/1000000), (1/500000), (-1/250000), (-1/500000)],
        [(-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000), (1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000)],
        [(-1/500000), (1/500000), (3/500000), (3/250000), (3/500000), (1/500000), (1/500000), (-3/500000), (3/250000), (3/500000)],
        [(-1/250000), (1/250000), (3/250000), (3/125000), (3/250000), (1/250000), (1/250000), (-3/250000), (3/125000), (3/250000)],
        [(-1/500000), (1/500000), (3/500000), (3/250000), (3/500000), (1/500000), (1/500000), (-3/500000), (3/250000), (3/500000)],
        [(-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000), (1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000)],
        [(-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000), (1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000)],
        [(1/500000), (-1/500000), (-3/500000), (-3/250000), (-3/500000), (-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000)],
        [(-1/250000), (1/250000), (3/250000), (3/125000), (3/250000), (1/250000), (1/250000), (-3/250000), (3/125000), (3/250000)],
        [(-1/500000), (1/500000), (3/500000), (3/250000), (3/500000), (1/500000), (1/500000), (-3/500000), (3/250000), (3/500000)]
      ]
    ],
    [
      [
        [(-25061/1000000), (22527/200000), (22527/200000), (-27071/250000), (-25061/1000000), (27071/250000), (-22527/200000), (22527/200000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)],
        [(-27071/250000), (-25911/1000000), (-25911/1000000), (134731/500000), (-27071/250000), (-134731/500000), (25911/1000000), (-25911/1000000)],
        [(-25061/1000000), (22527/200000), (22527/200000), (-27071/250000), (-25061/1000000), (27071/250000), (-22527/200000), (22527/200000)],
        [(27071/250000), (25911/1000000), (25911/1000000), (-134731/500000), (27071/250000), (134731/500000), (-25911/1000000), (25911/1000000)],
        [(-22527/200000), (9411/1000000), (9411/1000000), (25911/1000000), (-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)]
      ],
      [
        [(59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000), (59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)],
        [(214281/1000000), (-48017/200000), (-48017/200000), (486087/1000000), (214281/1000000), (-486087/1000000), (48017/200000), (-48017/200000)],
        [(59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000), (59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500)],
        [(-214281/1000000), (48017/200000), (48017/200000), (-486087/1000000), (-214281/1000000), (486087/1000000), (-48017/200000), (48017/200000)],
        [(4213/62500), (-26939/200000), (-26939/200000), (48017/200000), (4213/62500), (-48017/200000), (26939/200000), (-26939/200000)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)]
      ],
      [
        [(26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000), (26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)],
        [(33713/1000000), (58747/125000), (58747/125000), (-431311/500000), (33713/1000000), (431311/500000), (-58747/125000), (58747/125000)],
        [(26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000), (26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000)],
        [(-33713/1000000), (-58747/125000), (-58747/125000), (431311/500000), (-33713/1000000), (-431311/500000), (58747/125000), (-58747/125000)],
        [(5047/500000), (246317/1000000), (246317/1000000), (-58747/125000), (5047/500000), (58747/125000), (-246317/1000000), (246317/1000000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)]
      ],
      [
        [(12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000), (12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)],
        [(59857/1000000), (-79573/200000), (-79573/200000), (792249/1000000), (59857/1000000), (-792249/1000000), (79573/200000), (-79573/200000)],
        [(12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000), (12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000)],
        [(-59857/1000000), (79573/200000), (79573/200000), (-792249/1000000), (-59857/1000000), (792249/1000000), (-79573/200000), (79573/200000)],
        [(44533/1000000), (-205049/1000000), (-205049/1000000), (79573/200000), (44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)]
      ],
      [
        [(-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000), (-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)],
        [(-72843/1000000), (138297/500000), (138297/500000), (-112287/200000), (-72843/1000000), (112287/200000), (-138297/500000), (138297/500000)],
        [(-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000), (-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000)],
        [(72843/1000000), (-138297/500000), (-138297/500000), (112287/200000), (72843/1000000), (-112287/200000), (138297/500000), (-138297/500000)],
        [(-16459/1000000), (130493/1000000), (130493/1000000), (-138297/500000), (-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)]
      ],
      [
        [(-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000), (-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)],
        [(-2577/100000), (-97863/1000000), (-97863/1000000), (1419/6250), (-2577/100000), (-1419/6250), (97863/1000000), (-97863/1000000)],
        [(-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000), (-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000)],
        [(2577/100000), (97863/1000000), (97863/1000000), (-1419/6250), (2577/100000), (1419/6250), (-97863/1000000), (97863/1000000)],
        [(5393/1000000), (-5019/125000), (-5019/125000), (97863/1000000), (5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)]
      ],
      [
        [(-98/15625), (863/125000), (863/125000), (-48439/1000000), (-98/15625), (48439/1000000), (-863/125000), (863/125000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)],
        [(-48439/1000000), (932/15625), (932/15625), (-11751/100000), (-48439/1000000), (11751/100000), (-932/15625), (932/15625)],
        [(-98/15625), (863/125000), (863/125000), (-48439/1000000), (-98/15625), (48439/1000000), (-863/125000), (863/125000)],
        [(48439/1000000), (-932/15625), (-932/15625), (11751/100000), (48439/1000000), (-11751/100000), (932/15625), (-932/15625)],
        [(-863/125000), (45601/1000000), (45601/1000000), (-932/15625), (-863/125000), (932/15625), (-45601/1000000), (45601/1000000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)]
      ],
      [
        [(-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000), (-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)],
        [(-30411/1000000), (-29149/500000), (-29149/500000), (18111/250000), (-30411/1000000), (-18111/250000), (29149/500000), (-29149/500000)],
        [(-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000), (-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000)],
        [(30411/1000000), (29149/500000), (29149/500000), (-18111/250000), (30411/1000000), (18111/250000), (-29149/500000), (29149/500000)],
        [(1451/1000000), (-5313/1000000), (-5313/1000000), (29149/500000), (1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)]
      ]
    ],
    [
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ]
    ],
    [
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ]
    ],
    [
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ]
    ],
    [
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ]
    ]];
    let Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun k i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        ((((((raw b).getD k.val []).getD ((idx b).idxOf i.val) []).getD
          ((idx b).idxOf j.val) 0) : ℚ) : ℝ)
      else 0;
    let α : ℝ := 556 / 557;
    let δ : ℝ := 1 / 557;
    let Λ : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM;
    let Corr : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      ∑ j : Fin 8, ((2 * t - 1) ^ j.val) • Cj j;
    let Corrp : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      ∑ j : Fin 8, (2 * (j.val : ℝ) * (2 * t - 1) ^ (j.val - 1)) • Cj j;
    let S : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (t • Λ - (p t / (2 * t)) • 1) + (t * p t) • Corr t;
    let Sp : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (Λ + (1 / (2 * t ^ 2) + 1 / 2) • 1) +
      (1 - 3 * t ^ 2) • Corr t + (t * p t) • Corrp t;
    let B : ℝ → Mat24 := fun t => (M t).transpose * C t;
    let R : ℝ → Mat24 := fun t => B t * (G + a t • L) +
      (M t).transpose * V0 t - (1 / 2 : ℝ) • (1 : Mat24);
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j =>
      (R t i j : ℂ) + Complex.I * (B t i j : ℂ);
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ);
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
    let F : Matrix (Fin 24) (Fin 24) ℂ := Gc + Complex.I • 1;
    let Qinput : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (((1 / 4 + 1 / t ^ 2 : ℝ) : ℂ)) • 1 +
      (((p t)⁻¹ : ℝ) : ℂ) • (F.conjTranspose * F);
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t => (s t : ℂ) • (Xc * Z t);
    let Kp : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j => deriv (fun v => K v i j) t;
    let Pm : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (Z t).conjTranspose * Z t - Kp t - (δ : ℂ) • Qinput t;
    let rho : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i;
    let H : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      rho (Pm t) - (α * p t)⁻¹ • (S t * S t) + Sp t;
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let tab : Fin 8 → B557.Raw3 :=
      ![B557.P_g0, B557.P_g1, B557.P_g2, B557.P_g3,
        B557.P_g4, B557.P_g5, B557.P_g6, B557.P_g7];
    let den : Fin 8 → ℝ :=
      ![9677875000000000, 9677875000000000, 9677875000000000,
        9677875000000000, 557, 557, 557, 557];
    let Q : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        B557.pev (B557.pget (tab b)
          ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z / den b
      else 0;
    Q i j = (4 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 *
      (1 + z ^ 2) ^ 18) * H (2 * z / (1 + z ^ 2)) i j := by
  change Q z i j = μ z * H (2*z/(1+z^2)) i j
  rcases hi with hi | hi
  · have ei : i = (6 : Fin (24+24)) := Fin.ext hi
    subst i
    fin_cases j
    · exact physical_6_0 z hz0 hz1
    · exact physical_6_1 z hz0 hz1
    · exact physical_6_2 z hz0 hz1
    · exact physical_6_3 z hz0 hz1
    · exact physical_6_4 z hz0 hz1
    · exact physical_6_5 z hz0 hz1
    · exact physical_6_6 z hz0 hz1
    · exact physical_6_7 z hz0 hz1
    · exact physical_6_8 z hz0 hz1
    · exact physical_6_9 z hz0 hz1
    · exact physical_6_10 z hz0 hz1
    · exact physical_6_11 z hz0 hz1
    · exact physical_6_12 z hz0 hz1
    · exact physical_6_13 z hz0 hz1
    · exact physical_6_14 z hz0 hz1
    · exact physical_6_15 z hz0 hz1
    · exact physical_6_16 z hz0 hz1
    · exact physical_6_17 z hz0 hz1
    · exact physical_6_18 z hz0 hz1
    · exact physical_6_19 z hz0 hz1
    · exact physical_6_20 z hz0 hz1
    · exact physical_6_21 z hz0 hz1
    · exact physical_6_22 z hz0 hz1
    · exact physical_6_23 z hz0 hz1
    · exact physical_6_24 z hz0 hz1
    · exact physical_6_25 z hz0 hz1
    · exact physical_6_26 z hz0 hz1
    · exact physical_6_27 z hz0 hz1
    · exact physical_6_28 z hz0 hz1
    · exact physical_6_29 z hz0 hz1
    · exact physical_6_30 z hz0 hz1
    · exact physical_6_31 z hz0 hz1
    · exact physical_6_32 z hz0 hz1
    · exact physical_6_33 z hz0 hz1
    · exact physical_6_34 z hz0 hz1
    · exact physical_6_35 z hz0 hz1
    · exact physical_6_36 z hz0 hz1
    · exact physical_6_37 z hz0 hz1
    · exact physical_6_38 z hz0 hz1
    · exact physical_6_39 z hz0 hz1
    · exact physical_6_40 z hz0 hz1
    · exact physical_6_41 z hz0 hz1
    · exact physical_6_42 z hz0 hz1
    · exact physical_6_43 z hz0 hz1
    · exact physical_6_44 z hz0 hz1
    · exact physical_6_45 z hz0 hz1
    · exact physical_6_46 z hz0 hz1
    · exact physical_6_47 z hz0 hz1
  · have ei : i = (30 : Fin (24+24)) := Fin.ext hi
    subst i
    fin_cases j
    · exact physical_30_0 z hz0 hz1
    · exact physical_30_1 z hz0 hz1
    · exact physical_30_2 z hz0 hz1
    · exact physical_30_3 z hz0 hz1
    · exact physical_30_4 z hz0 hz1
    · exact physical_30_5 z hz0 hz1
    · exact physical_30_6 z hz0 hz1
    · exact physical_30_7 z hz0 hz1
    · exact physical_30_8 z hz0 hz1
    · exact physical_30_9 z hz0 hz1
    · exact physical_30_10 z hz0 hz1
    · exact physical_30_11 z hz0 hz1
    · exact physical_30_12 z hz0 hz1
    · exact physical_30_13 z hz0 hz1
    · exact physical_30_14 z hz0 hz1
    · exact physical_30_15 z hz0 hz1
    · exact physical_30_16 z hz0 hz1
    · exact physical_30_17 z hz0 hz1
    · exact physical_30_18 z hz0 hz1
    · exact physical_30_19 z hz0 hz1
    · exact physical_30_20 z hz0 hz1
    · exact physical_30_21 z hz0 hz1
    · exact physical_30_22 z hz0 hz1
    · exact physical_30_23 z hz0 hz1
    · exact physical_30_24 z hz0 hz1
    · exact physical_30_25 z hz0 hz1
    · exact physical_30_26 z hz0 hz1
    · exact physical_30_27 z hz0 hz1
    · exact physical_30_28 z hz0 hz1
    · exact physical_30_29 z hz0 hz1
    · exact physical_30_30 z hz0 hz1
    · exact physical_30_31 z hz0 hz1
    · exact physical_30_32 z hz0 hz1
    · exact physical_30_33 z hz0 hz1
    · exact physical_30_34 z hz0 hz1
    · exact physical_30_35 z hz0 hz1
    · exact physical_30_36 z hz0 hz1
    · exact physical_30_37 z hz0 hz1
    · exact physical_30_38 z hz0 hz1
    · exact physical_30_39 z hz0 hz1
    · exact physical_30_40 z hz0 hz1
    · exact physical_30_41 z hz0 hz1
    · exact physical_30_42 z hz0 hz1
    · exact physical_30_43 z hz0 hz1
    · exact physical_30_44 z hz0 hz1
    · exact physical_30_45 z hz0 hz1
    · exact physical_30_46 z hz0 hz1
    · exact physical_30_47 z hz0 hz1
end CPhysUnit557Rows06_07Clearing272
