import CPhysUnit557Rows06Completed272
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



theorem H_value_7_0 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 0 = (if (0 : Fin (24+24)) = 7 then d7 h else 0) + (if (0 : Fin (24+24)) = 23 then o7 h else 0) + (if (0 : Fin (24+24)) = 32 then u7 h else 0) + (if (0 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 0 (Corr_row_7 h 0) (Corrp_row_7 h 0) (correction_products_7 h 0)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 0 = ZPN209.litN h (s h) 7 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 0).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 0 = (extra h 7 0).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_1 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 1 = (if (1 : Fin (24+24)) = 7 then d7 h else 0) + (if (1 : Fin (24+24)) = 23 then o7 h else 0) + (if (1 : Fin (24+24)) = 32 then u7 h else 0) + (if (1 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 1 (Corr_row_7 h 1) (Corrp_row_7 h 1) (correction_products_7 h 1)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 1 = ZPN209.litN h (s h) 7 1 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 1).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 1 = (extra h 7 1).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_2 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 2 = (if (2 : Fin (24+24)) = 7 then d7 h else 0) + (if (2 : Fin (24+24)) = 23 then o7 h else 0) + (if (2 : Fin (24+24)) = 32 then u7 h else 0) + (if (2 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 2 (Corr_row_7 h 2) (Corrp_row_7 h 2) (correction_products_7 h 2)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 2 = ZPN209.litN h (s h) 7 2 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 2).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 2 = (extra h 7 2).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_3 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 3 = (if (3 : Fin (24+24)) = 7 then d7 h else 0) + (if (3 : Fin (24+24)) = 23 then o7 h else 0) + (if (3 : Fin (24+24)) = 32 then u7 h else 0) + (if (3 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 3 (Corr_row_7 h 3) (Corrp_row_7 h 3) (correction_products_7 h 3)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 3 = ZPN209.litN h (s h) 7 3 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 3).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 3 = (extra h 7 3).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_4 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 4 = (if (4 : Fin (24+24)) = 7 then d7 h else 0) + (if (4 : Fin (24+24)) = 23 then o7 h else 0) + (if (4 : Fin (24+24)) = 32 then u7 h else 0) + (if (4 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 4 (Corr_row_7 h 4) (Corrp_row_7 h 4) (correction_products_7 h 4)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 4 = ZPN209.litN h (s h) 7 4 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 4).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 4 = (extra h 7 4).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_5 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 5 = (if (5 : Fin (24+24)) = 7 then d7 h else 0) + (if (5 : Fin (24+24)) = 23 then o7 h else 0) + (if (5 : Fin (24+24)) = 32 then u7 h else 0) + (if (5 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 5 (Corr_row_7 h 5) (Corrp_row_7 h 5) (correction_products_7 h 5)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 5 = ZPN209.litN h (s h) 7 5 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 5).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 5 = (extra h 7 5).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_6 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 6 = (if (6 : Fin (24+24)) = 7 then d7 h else 0) + (if (6 : Fin (24+24)) = 23 then o7 h else 0) + (if (6 : Fin (24+24)) = 32 then u7 h else 0) + (if (6 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 6 (Corr_row_7 h 6) (Corrp_row_7 h 6) (correction_products_7 h 6)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 6 = ZPN209.litN h (s h) 7 6 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 6).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 6 = (extra h 7 6).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_7 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 7 = (if (7 : Fin (24+24)) = 7 then d7 h else 0) + (if (7 : Fin (24+24)) = 23 then o7 h else 0) + (if (7 : Fin (24+24)) = 32 then u7 h else 0) + (if (7 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 7 (Corr_row_7 h 7) (Corrp_row_7 h 7) (correction_products_7 h 7)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 7 = ZPN209.litN h (s h) 7 7 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 7).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 7 = (extra h 7 7).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring
  all_goals
    have hc : (p h : ℂ) * (q h : ℂ)⁻¹ ^ 2 * 4 =
        ((p h * (q h)⁻¹ ^ 2 * 4 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hc]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    <;> ring

theorem H_value_7_8 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 8 = (if (8 : Fin (24+24)) = 7 then d7 h else 0) + (if (8 : Fin (24+24)) = 23 then o7 h else 0) + (if (8 : Fin (24+24)) = 32 then u7 h else 0) + (if (8 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 8 (Corr_row_7 h 8) (Corrp_row_7 h 8) (correction_products_7 h 8)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 8 = ZPN209.litN h (s h) 7 8 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 8).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 8 = (extra h 7 8).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_9 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 9 = (if (9 : Fin (24+24)) = 7 then d7 h else 0) + (if (9 : Fin (24+24)) = 23 then o7 h else 0) + (if (9 : Fin (24+24)) = 32 then u7 h else 0) + (if (9 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 9 (Corr_row_7 h 9) (Corrp_row_7 h 9) (correction_products_7 h 9)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 9 = ZPN209.litN h (s h) 7 9 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 9).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 9 = (extra h 7 9).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_10 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 10 = (if (10 : Fin (24+24)) = 7 then d7 h else 0) + (if (10 : Fin (24+24)) = 23 then o7 h else 0) + (if (10 : Fin (24+24)) = 32 then u7 h else 0) + (if (10 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 10 (Corr_row_7 h 10) (Corrp_row_7 h 10) (correction_products_7 h 10)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 10 = ZPN209.litN h (s h) 7 10 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 10).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 10 = (extra h 7 10).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_11 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 11 = (if (11 : Fin (24+24)) = 7 then d7 h else 0) + (if (11 : Fin (24+24)) = 23 then o7 h else 0) + (if (11 : Fin (24+24)) = 32 then u7 h else 0) + (if (11 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 11 (Corr_row_7 h 11) (Corrp_row_7 h 11) (correction_products_7 h 11)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 11 = ZPN209.litN h (s h) 7 11 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 11).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 11 = (extra h 7 11).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_12 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 12 = (if (12 : Fin (24+24)) = 7 then d7 h else 0) + (if (12 : Fin (24+24)) = 23 then o7 h else 0) + (if (12 : Fin (24+24)) = 32 then u7 h else 0) + (if (12 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 12 (Corr_row_7 h 12) (Corrp_row_7 h 12) (correction_products_7 h 12)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 12 = ZPN209.litN h (s h) 7 12 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 12).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 12 = (extra h 7 12).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_13 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 13 = (if (13 : Fin (24+24)) = 7 then d7 h else 0) + (if (13 : Fin (24+24)) = 23 then o7 h else 0) + (if (13 : Fin (24+24)) = 32 then u7 h else 0) + (if (13 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 13 (Corr_row_7 h 13) (Corrp_row_7 h 13) (correction_products_7 h 13)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 13 = ZPN209.litN h (s h) 7 13 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 13).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 13 = (extra h 7 13).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_14 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 14 = (if (14 : Fin (24+24)) = 7 then d7 h else 0) + (if (14 : Fin (24+24)) = 23 then o7 h else 0) + (if (14 : Fin (24+24)) = 32 then u7 h else 0) + (if (14 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 14 (Corr_row_7 h 14) (Corrp_row_7 h 14) (correction_products_7 h 14)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 14 = ZPN209.litN h (s h) 7 14 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 14).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 14 = (extra h 7 14).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_15 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 15 = (if (15 : Fin (24+24)) = 7 then d7 h else 0) + (if (15 : Fin (24+24)) = 23 then o7 h else 0) + (if (15 : Fin (24+24)) = 32 then u7 h else 0) + (if (15 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 15 (Corr_row_7 h 15) (Corrp_row_7 h 15) (correction_products_7 h 15)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 15 = ZPN209.litN h (s h) 7 15 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 15).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 15 = (extra h 7 15).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_16 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 16 = (if (16 : Fin (24+24)) = 7 then d7 h else 0) + (if (16 : Fin (24+24)) = 23 then o7 h else 0) + (if (16 : Fin (24+24)) = 32 then u7 h else 0) + (if (16 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 16 (Corr_row_7 h 16) (Corrp_row_7 h 16) (correction_products_7 h 16)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 16 = ZPN209.litN h (s h) 7 16 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 16).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 16 = (extra h 7 16).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_17 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 17 = (if (17 : Fin (24+24)) = 7 then d7 h else 0) + (if (17 : Fin (24+24)) = 23 then o7 h else 0) + (if (17 : Fin (24+24)) = 32 then u7 h else 0) + (if (17 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 17 (Corr_row_7 h 17) (Corrp_row_7 h 17) (correction_products_7 h 17)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 17 = ZPN209.litN h (s h) 7 17 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 17).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 17 = (extra h 7 17).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_18 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 18 = (if (18 : Fin (24+24)) = 7 then d7 h else 0) + (if (18 : Fin (24+24)) = 23 then o7 h else 0) + (if (18 : Fin (24+24)) = 32 then u7 h else 0) + (if (18 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 18 (Corr_row_7 h 18) (Corrp_row_7 h 18) (correction_products_7 h 18)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 18 = ZPN209.litN h (s h) 7 18 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 18).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 18 = (extra h 7 18).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_19 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 19 = (if (19 : Fin (24+24)) = 7 then d7 h else 0) + (if (19 : Fin (24+24)) = 23 then o7 h else 0) + (if (19 : Fin (24+24)) = 32 then u7 h else 0) + (if (19 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 19 (Corr_row_7 h 19) (Corrp_row_7 h 19) (correction_products_7 h 19)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 19 = ZPN209.litN h (s h) 7 19 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 19).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 19 = (extra h 7 19).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_20 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 20 = (if (20 : Fin (24+24)) = 7 then d7 h else 0) + (if (20 : Fin (24+24)) = 23 then o7 h else 0) + (if (20 : Fin (24+24)) = 32 then u7 h else 0) + (if (20 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 20 (Corr_row_7 h 20) (Corrp_row_7 h 20) (correction_products_7 h 20)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 20 = ZPN209.litN h (s h) 7 20 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 20).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 20 = (extra h 7 20).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_21 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 21 = (if (21 : Fin (24+24)) = 7 then d7 h else 0) + (if (21 : Fin (24+24)) = 23 then o7 h else 0) + (if (21 : Fin (24+24)) = 32 then u7 h else 0) + (if (21 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 21 (Corr_row_7 h 21) (Corrp_row_7 h 21) (correction_products_7 h 21)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 21 = ZPN209.litN h (s h) 7 21 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 21).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 21 = (extra h 7 21).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_22 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 22 = (if (22 : Fin (24+24)) = 7 then d7 h else 0) + (if (22 : Fin (24+24)) = 23 then o7 h else 0) + (if (22 : Fin (24+24)) = 32 then u7 h else 0) + (if (22 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 22 (Corr_row_7 h 22) (Corrp_row_7 h 22) (correction_products_7 h 22)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 22 = ZPN209.litN h (s h) 7 22 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 22).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 22 = (extra h 7 22).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_23 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 23 = (if (23 : Fin (24+24)) = 7 then d7 h else 0) + (if (23 : Fin (24+24)) = 23 then o7 h else 0) + (if (23 : Fin (24+24)) = 32 then u7 h else 0) + (if (23 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 23 (Corr_row_7 h 23) (Corrp_row_7 h 23) (correction_products_7 h 23)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 23 = ZPN209.litN h (s h) 7 23 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 23).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 23 = (extra h 7 23).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_24 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 24 = (if (24 : Fin (24+24)) = 7 then d7 h else 0) + (if (24 : Fin (24+24)) = 23 then o7 h else 0) + (if (24 : Fin (24+24)) = 32 then u7 h else 0) + (if (24 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 24 (Corr_row_7 h 24) (Corrp_row_7 h 24) (correction_products_7 h 24)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 24 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 0).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 24 = -(extra h 7 0).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_25 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 25 = (if (25 : Fin (24+24)) = 7 then d7 h else 0) + (if (25 : Fin (24+24)) = 23 then o7 h else 0) + (if (25 : Fin (24+24)) = 32 then u7 h else 0) + (if (25 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 25 (Corr_row_7 h 25) (Corrp_row_7 h 25) (correction_products_7 h 25)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 25 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 1).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 25 = -(extra h 7 1).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_26 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 26 = (if (26 : Fin (24+24)) = 7 then d7 h else 0) + (if (26 : Fin (24+24)) = 23 then o7 h else 0) + (if (26 : Fin (24+24)) = 32 then u7 h else 0) + (if (26 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 26 (Corr_row_7 h 26) (Corrp_row_7 h 26) (correction_products_7 h 26)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 26 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 2).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 26 = -(extra h 7 2).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_27 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 27 = (if (27 : Fin (24+24)) = 7 then d7 h else 0) + (if (27 : Fin (24+24)) = 23 then o7 h else 0) + (if (27 : Fin (24+24)) = 32 then u7 h else 0) + (if (27 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 27 (Corr_row_7 h 27) (Corrp_row_7 h 27) (correction_products_7 h 27)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 27 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 3).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 27 = -(extra h 7 3).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_28 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 28 = (if (28 : Fin (24+24)) = 7 then d7 h else 0) + (if (28 : Fin (24+24)) = 23 then o7 h else 0) + (if (28 : Fin (24+24)) = 32 then u7 h else 0) + (if (28 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 28 (Corr_row_7 h 28) (Corrp_row_7 h 28) (correction_products_7 h 28)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 28 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 4).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 28 = -(extra h 7 4).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_29 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 29 = (if (29 : Fin (24+24)) = 7 then d7 h else 0) + (if (29 : Fin (24+24)) = 23 then o7 h else 0) + (if (29 : Fin (24+24)) = 32 then u7 h else 0) + (if (29 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 29 (Corr_row_7 h 29) (Corrp_row_7 h 29) (correction_products_7 h 29)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 29 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 5).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 29 = -(extra h 7 5).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_30 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 30 = (if (30 : Fin (24+24)) = 7 then d7 h else 0) + (if (30 : Fin (24+24)) = 23 then o7 h else 0) + (if (30 : Fin (24+24)) = 32 then u7 h else 0) + (if (30 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 30 (Corr_row_7 h 30) (Corrp_row_7 h 30) (correction_products_7 h 30)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 30 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 6).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 30 = -(extra h 7 6).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_31 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 31 = (if (31 : Fin (24+24)) = 7 then d7 h else 0) + (if (31 : Fin (24+24)) = 23 then o7 h else 0) + (if (31 : Fin (24+24)) = 32 then u7 h else 0) + (if (31 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 31 (Corr_row_7 h 31) (Corrp_row_7 h 31) (correction_products_7 h 31)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 31 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 7).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 31 = -(extra h 7 7).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring
  all_goals
    have hc : (p h : ℂ) * (q h : ℂ)⁻¹ ^ 2 * 4 =
        ((p h * (q h)⁻¹ ^ 2 * 4 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hc]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    <;> ring

theorem H_value_7_32 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 32 = (if (32 : Fin (24+24)) = 7 then d7 h else 0) + (if (32 : Fin (24+24)) = 23 then o7 h else 0) + (if (32 : Fin (24+24)) = 32 then u7 h else 0) + (if (32 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 32 (Corr_row_7 h 32) (Corrp_row_7 h 32) (correction_products_7 h 32)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 32 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 8).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 32 = -(extra h 7 8).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_33 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 33 = (if (33 : Fin (24+24)) = 7 then d7 h else 0) + (if (33 : Fin (24+24)) = 23 then o7 h else 0) + (if (33 : Fin (24+24)) = 32 then u7 h else 0) + (if (33 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 33 (Corr_row_7 h 33) (Corrp_row_7 h 33) (correction_products_7 h 33)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 33 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 9).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 33 = -(extra h 7 9).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_34 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 34 = (if (34 : Fin (24+24)) = 7 then d7 h else 0) + (if (34 : Fin (24+24)) = 23 then o7 h else 0) + (if (34 : Fin (24+24)) = 32 then u7 h else 0) + (if (34 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 34 (Corr_row_7 h 34) (Corrp_row_7 h 34) (correction_products_7 h 34)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 34 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 10).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 34 = -(extra h 7 10).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_35 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 35 = (if (35 : Fin (24+24)) = 7 then d7 h else 0) + (if (35 : Fin (24+24)) = 23 then o7 h else 0) + (if (35 : Fin (24+24)) = 32 then u7 h else 0) + (if (35 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 35 (Corr_row_7 h 35) (Corrp_row_7 h 35) (correction_products_7 h 35)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 35 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 11).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 35 = -(extra h 7 11).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_36 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 36 = (if (36 : Fin (24+24)) = 7 then d7 h else 0) + (if (36 : Fin (24+24)) = 23 then o7 h else 0) + (if (36 : Fin (24+24)) = 32 then u7 h else 0) + (if (36 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 36 (Corr_row_7 h 36) (Corrp_row_7 h 36) (correction_products_7 h 36)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 36 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 12).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 36 = -(extra h 7 12).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_37 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 37 = (if (37 : Fin (24+24)) = 7 then d7 h else 0) + (if (37 : Fin (24+24)) = 23 then o7 h else 0) + (if (37 : Fin (24+24)) = 32 then u7 h else 0) + (if (37 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 37 (Corr_row_7 h 37) (Corrp_row_7 h 37) (correction_products_7 h 37)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 37 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 13).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 37 = -(extra h 7 13).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_38 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 38 = (if (38 : Fin (24+24)) = 7 then d7 h else 0) + (if (38 : Fin (24+24)) = 23 then o7 h else 0) + (if (38 : Fin (24+24)) = 32 then u7 h else 0) + (if (38 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 38 (Corr_row_7 h 38) (Corrp_row_7 h 38) (correction_products_7 h 38)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 38 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 14).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 38 = -(extra h 7 14).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_39 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 39 = (if (39 : Fin (24+24)) = 7 then d7 h else 0) + (if (39 : Fin (24+24)) = 23 then o7 h else 0) + (if (39 : Fin (24+24)) = 32 then u7 h else 0) + (if (39 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 39 (Corr_row_7 h 39) (Corrp_row_7 h 39) (correction_products_7 h 39)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 39 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 15).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 39 = -(extra h 7 15).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_40 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 40 = (if (40 : Fin (24+24)) = 7 then d7 h else 0) + (if (40 : Fin (24+24)) = 23 then o7 h else 0) + (if (40 : Fin (24+24)) = 32 then u7 h else 0) + (if (40 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 40 (Corr_row_7 h 40) (Corrp_row_7 h 40) (correction_products_7 h 40)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 40 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 16).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 40 = -(extra h 7 16).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_41 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 41 = (if (41 : Fin (24+24)) = 7 then d7 h else 0) + (if (41 : Fin (24+24)) = 23 then o7 h else 0) + (if (41 : Fin (24+24)) = 32 then u7 h else 0) + (if (41 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 41 (Corr_row_7 h 41) (Corrp_row_7 h 41) (correction_products_7 h 41)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 41 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 17).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 41 = -(extra h 7 17).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_42 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 42 = (if (42 : Fin (24+24)) = 7 then d7 h else 0) + (if (42 : Fin (24+24)) = 23 then o7 h else 0) + (if (42 : Fin (24+24)) = 32 then u7 h else 0) + (if (42 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 42 (Corr_row_7 h 42) (Corrp_row_7 h 42) (correction_products_7 h 42)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 42 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 18).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 42 = -(extra h 7 18).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_43 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 43 = (if (43 : Fin (24+24)) = 7 then d7 h else 0) + (if (43 : Fin (24+24)) = 23 then o7 h else 0) + (if (43 : Fin (24+24)) = 32 then u7 h else 0) + (if (43 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 43 (Corr_row_7 h 43) (Corrp_row_7 h 43) (correction_products_7 h 43)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 43 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 19).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 43 = -(extra h 7 19).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_44 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 44 = (if (44 : Fin (24+24)) = 7 then d7 h else 0) + (if (44 : Fin (24+24)) = 23 then o7 h else 0) + (if (44 : Fin (24+24)) = 32 then u7 h else 0) + (if (44 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 44 (Corr_row_7 h 44) (Corrp_row_7 h 44) (correction_products_7 h 44)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 44 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 20).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 44 = -(extra h 7 20).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_45 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 45 = (if (45 : Fin (24+24)) = 7 then d7 h else 0) + (if (45 : Fin (24+24)) = 23 then o7 h else 0) + (if (45 : Fin (24+24)) = 32 then u7 h else 0) + (if (45 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 45 (Corr_row_7 h 45) (Corrp_row_7 h 45) (correction_products_7 h 45)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 45 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 21).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 45 = -(extra h 7 21).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_46 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 46 = (if (46 : Fin (24+24)) = 7 then d7 h else 0) + (if (46 : Fin (24+24)) = 23 then o7 h else 0) + (if (46 : Fin (24+24)) = 32 then u7 h else 0) + (if (46 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 46 (Corr_row_7 h 46) (Corrp_row_7 h 46) (correction_products_7 h 46)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 46 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 22).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 46 = -(extra h 7 22).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_7_47 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 7 47 = (if (47 : Fin (24+24)) = 7 then d7 h else 0) + (if (47 : Fin (24+24)) = 23 then o7 h else 0) + (if (47 : Fin (24+24)) = 32 then u7 h else 0) + (if (47 : Fin (24+24)) = 46 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 7 47 (Corr_row_7 h 47) (Corrp_row_7 h 47) (correction_products_7 h 47)]
  rw [mode_square_row_7, lambda_row_7]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 7 47 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 23).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 7 47 = -(extra h 7 23).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_row_7 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (j : Fin (24+24)) : H h 7 j = (if j = 7 then d7 h else 0) + (if j = 23 then o7 h else 0) + (if j = 32 then u7 h else 0) + (if j = 46 then 3 * α else 0) := by
  fin_cases j
  · exact H_value_7_0 h hh0 hh1
  · exact H_value_7_1 h hh0 hh1
  · exact H_value_7_2 h hh0 hh1
  · exact H_value_7_3 h hh0 hh1
  · exact H_value_7_4 h hh0 hh1
  · exact H_value_7_5 h hh0 hh1
  · exact H_value_7_6 h hh0 hh1
  · exact H_value_7_7 h hh0 hh1
  · exact H_value_7_8 h hh0 hh1
  · exact H_value_7_9 h hh0 hh1
  · exact H_value_7_10 h hh0 hh1
  · exact H_value_7_11 h hh0 hh1
  · exact H_value_7_12 h hh0 hh1
  · exact H_value_7_13 h hh0 hh1
  · exact H_value_7_14 h hh0 hh1
  · exact H_value_7_15 h hh0 hh1
  · exact H_value_7_16 h hh0 hh1
  · exact H_value_7_17 h hh0 hh1
  · exact H_value_7_18 h hh0 hh1
  · exact H_value_7_19 h hh0 hh1
  · exact H_value_7_20 h hh0 hh1
  · exact H_value_7_21 h hh0 hh1
  · exact H_value_7_22 h hh0 hh1
  · exact H_value_7_23 h hh0 hh1
  · exact H_value_7_24 h hh0 hh1
  · exact H_value_7_25 h hh0 hh1
  · exact H_value_7_26 h hh0 hh1
  · exact H_value_7_27 h hh0 hh1
  · exact H_value_7_28 h hh0 hh1
  · exact H_value_7_29 h hh0 hh1
  · exact H_value_7_30 h hh0 hh1
  · exact H_value_7_31 h hh0 hh1
  · exact H_value_7_32 h hh0 hh1
  · exact H_value_7_33 h hh0 hh1
  · exact H_value_7_34 h hh0 hh1
  · exact H_value_7_35 h hh0 hh1
  · exact H_value_7_36 h hh0 hh1
  · exact H_value_7_37 h hh0 hh1
  · exact H_value_7_38 h hh0 hh1
  · exact H_value_7_39 h hh0 hh1
  · exact H_value_7_40 h hh0 hh1
  · exact H_value_7_41 h hh0 hh1
  · exact H_value_7_42 h hh0 hh1
  · exact H_value_7_43 h hh0 hh1
  · exact H_value_7_44 h hh0 hh1
  · exact H_value_7_45 h hh0 hh1
  · exact H_value_7_46 h hh0 hh1
  · exact H_value_7_47 h hh0 hh1

theorem H_value_31_0 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 0 = (if (0 : Fin (24+24)) = 31 then d7 h else 0) + (if (0 : Fin (24+24)) = 47 then o7 h else 0) + (if (0 : Fin (24+24)) = 8 then -u7 h else 0) + (if (0 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 0 (Corr_row_31 h 0) (Corrp_row_31 h 0) (correction_products_31 h 0)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 0 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 0).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 0 = (extra h 7 0).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_1 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 1 = (if (1 : Fin (24+24)) = 31 then d7 h else 0) + (if (1 : Fin (24+24)) = 47 then o7 h else 0) + (if (1 : Fin (24+24)) = 8 then -u7 h else 0) + (if (1 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 1 (Corr_row_31 h 1) (Corrp_row_31 h 1) (correction_products_31 h 1)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 1 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 1).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 1 = (extra h 7 1).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_2 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 2 = (if (2 : Fin (24+24)) = 31 then d7 h else 0) + (if (2 : Fin (24+24)) = 47 then o7 h else 0) + (if (2 : Fin (24+24)) = 8 then -u7 h else 0) + (if (2 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 2 (Corr_row_31 h 2) (Corrp_row_31 h 2) (correction_products_31 h 2)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 2 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 2).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 2 = (extra h 7 2).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_3 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 3 = (if (3 : Fin (24+24)) = 31 then d7 h else 0) + (if (3 : Fin (24+24)) = 47 then o7 h else 0) + (if (3 : Fin (24+24)) = 8 then -u7 h else 0) + (if (3 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 3 (Corr_row_31 h 3) (Corrp_row_31 h 3) (correction_products_31 h 3)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 3 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 3).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 3 = (extra h 7 3).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_4 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 4 = (if (4 : Fin (24+24)) = 31 then d7 h else 0) + (if (4 : Fin (24+24)) = 47 then o7 h else 0) + (if (4 : Fin (24+24)) = 8 then -u7 h else 0) + (if (4 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 4 (Corr_row_31 h 4) (Corrp_row_31 h 4) (correction_products_31 h 4)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 4 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 4).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 4 = (extra h 7 4).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_5 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 5 = (if (5 : Fin (24+24)) = 31 then d7 h else 0) + (if (5 : Fin (24+24)) = 47 then o7 h else 0) + (if (5 : Fin (24+24)) = 8 then -u7 h else 0) + (if (5 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 5 (Corr_row_31 h 5) (Corrp_row_31 h 5) (correction_products_31 h 5)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 5 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 5).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 5 = (extra h 7 5).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_6 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 6 = (if (6 : Fin (24+24)) = 31 then d7 h else 0) + (if (6 : Fin (24+24)) = 47 then o7 h else 0) + (if (6 : Fin (24+24)) = 8 then -u7 h else 0) + (if (6 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 6 (Corr_row_31 h 6) (Corrp_row_31 h 6) (correction_products_31 h 6)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 6 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 6).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 6 = (extra h 7 6).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_7 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 7 = (if (7 : Fin (24+24)) = 31 then d7 h else 0) + (if (7 : Fin (24+24)) = 47 then o7 h else 0) + (if (7 : Fin (24+24)) = 8 then -u7 h else 0) + (if (7 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 7 (Corr_row_31 h 7) (Corrp_row_31 h 7) (correction_products_31 h 7)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 7 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 7).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 7 = (extra h 7 7).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring
  all_goals
    have hc : (p h : ℂ) * (q h : ℂ)⁻¹ ^ 2 * 4 =
        ((p h * (q h)⁻¹ ^ 2 * 4 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hc]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    <;> ring

theorem H_value_31_8 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 8 = (if (8 : Fin (24+24)) = 31 then d7 h else 0) + (if (8 : Fin (24+24)) = 47 then o7 h else 0) + (if (8 : Fin (24+24)) = 8 then -u7 h else 0) + (if (8 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 8 (Corr_row_31 h 8) (Corrp_row_31 h 8) (correction_products_31 h 8)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 8 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 8).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 8 = (extra h 7 8).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_9 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 9 = (if (9 : Fin (24+24)) = 31 then d7 h else 0) + (if (9 : Fin (24+24)) = 47 then o7 h else 0) + (if (9 : Fin (24+24)) = 8 then -u7 h else 0) + (if (9 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 9 (Corr_row_31 h 9) (Corrp_row_31 h 9) (correction_products_31 h 9)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 9 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 9).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 9 = (extra h 7 9).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_10 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 10 = (if (10 : Fin (24+24)) = 31 then d7 h else 0) + (if (10 : Fin (24+24)) = 47 then o7 h else 0) + (if (10 : Fin (24+24)) = 8 then -u7 h else 0) + (if (10 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 10 (Corr_row_31 h 10) (Corrp_row_31 h 10) (correction_products_31 h 10)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 10 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 10).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 10 = (extra h 7 10).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_11 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 11 = (if (11 : Fin (24+24)) = 31 then d7 h else 0) + (if (11 : Fin (24+24)) = 47 then o7 h else 0) + (if (11 : Fin (24+24)) = 8 then -u7 h else 0) + (if (11 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 11 (Corr_row_31 h 11) (Corrp_row_31 h 11) (correction_products_31 h 11)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 11 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 11).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 11 = (extra h 7 11).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_12 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 12 = (if (12 : Fin (24+24)) = 31 then d7 h else 0) + (if (12 : Fin (24+24)) = 47 then o7 h else 0) + (if (12 : Fin (24+24)) = 8 then -u7 h else 0) + (if (12 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 12 (Corr_row_31 h 12) (Corrp_row_31 h 12) (correction_products_31 h 12)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 12 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 12).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 12 = (extra h 7 12).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_13 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 13 = (if (13 : Fin (24+24)) = 31 then d7 h else 0) + (if (13 : Fin (24+24)) = 47 then o7 h else 0) + (if (13 : Fin (24+24)) = 8 then -u7 h else 0) + (if (13 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 13 (Corr_row_31 h 13) (Corrp_row_31 h 13) (correction_products_31 h 13)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 13 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 13).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 13 = (extra h 7 13).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_14 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 14 = (if (14 : Fin (24+24)) = 31 then d7 h else 0) + (if (14 : Fin (24+24)) = 47 then o7 h else 0) + (if (14 : Fin (24+24)) = 8 then -u7 h else 0) + (if (14 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 14 (Corr_row_31 h 14) (Corrp_row_31 h 14) (correction_products_31 h 14)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 14 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 14).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 14 = (extra h 7 14).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_15 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 15 = (if (15 : Fin (24+24)) = 31 then d7 h else 0) + (if (15 : Fin (24+24)) = 47 then o7 h else 0) + (if (15 : Fin (24+24)) = 8 then -u7 h else 0) + (if (15 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 15 (Corr_row_31 h 15) (Corrp_row_31 h 15) (correction_products_31 h 15)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 15 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 15).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 15 = (extra h 7 15).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_16 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 16 = (if (16 : Fin (24+24)) = 31 then d7 h else 0) + (if (16 : Fin (24+24)) = 47 then o7 h else 0) + (if (16 : Fin (24+24)) = 8 then -u7 h else 0) + (if (16 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 16 (Corr_row_31 h 16) (Corrp_row_31 h 16) (correction_products_31 h 16)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 16 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 16).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 16 = (extra h 7 16).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_17 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 17 = (if (17 : Fin (24+24)) = 31 then d7 h else 0) + (if (17 : Fin (24+24)) = 47 then o7 h else 0) + (if (17 : Fin (24+24)) = 8 then -u7 h else 0) + (if (17 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 17 (Corr_row_31 h 17) (Corrp_row_31 h 17) (correction_products_31 h 17)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 17 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 17).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 17 = (extra h 7 17).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_18 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 18 = (if (18 : Fin (24+24)) = 31 then d7 h else 0) + (if (18 : Fin (24+24)) = 47 then o7 h else 0) + (if (18 : Fin (24+24)) = 8 then -u7 h else 0) + (if (18 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 18 (Corr_row_31 h 18) (Corrp_row_31 h 18) (correction_products_31 h 18)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 18 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 18).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 18 = (extra h 7 18).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_19 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 19 = (if (19 : Fin (24+24)) = 31 then d7 h else 0) + (if (19 : Fin (24+24)) = 47 then o7 h else 0) + (if (19 : Fin (24+24)) = 8 then -u7 h else 0) + (if (19 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 19 (Corr_row_31 h 19) (Corrp_row_31 h 19) (correction_products_31 h 19)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 19 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 19).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 19 = (extra h 7 19).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_20 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 20 = (if (20 : Fin (24+24)) = 31 then d7 h else 0) + (if (20 : Fin (24+24)) = 47 then o7 h else 0) + (if (20 : Fin (24+24)) = 8 then -u7 h else 0) + (if (20 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 20 (Corr_row_31 h 20) (Corrp_row_31 h 20) (correction_products_31 h 20)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 20 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 20).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 20 = (extra h 7 20).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_21 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 21 = (if (21 : Fin (24+24)) = 31 then d7 h else 0) + (if (21 : Fin (24+24)) = 47 then o7 h else 0) + (if (21 : Fin (24+24)) = 8 then -u7 h else 0) + (if (21 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 21 (Corr_row_31 h 21) (Corrp_row_31 h 21) (correction_products_31 h 21)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 21 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 21).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 21 = (extra h 7 21).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_22 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 22 = (if (22 : Fin (24+24)) = 31 then d7 h else 0) + (if (22 : Fin (24+24)) = 47 then o7 h else 0) + (if (22 : Fin (24+24)) = 8 then -u7 h else 0) + (if (22 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 22 (Corr_row_31 h 22) (Corrp_row_31 h 22) (correction_products_31 h 22)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 22 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 22).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 22 = (extra h 7 22).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_23 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 23 = (if (23 : Fin (24+24)) = 31 then d7 h else 0) + (if (23 : Fin (24+24)) = 47 then o7 h else 0) + (if (23 : Fin (24+24)) = 8 then -u7 h else 0) + (if (23 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 23 (Corr_row_31 h 23) (Corrp_row_31 h 23) (correction_products_31 h 23)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 23 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 23).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 23 = (extra h 7 23).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_24 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 24 = (if (24 : Fin (24+24)) = 31 then d7 h else 0) + (if (24 : Fin (24+24)) = 47 then o7 h else 0) + (if (24 : Fin (24+24)) = 8 then -u7 h else 0) + (if (24 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 24 (Corr_row_31 h 24) (Corrp_row_31 h 24) (correction_products_31 h 24)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 24 = ZPN209.litN h (s h) 7 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 0).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 24 = (extra h 7 0).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_25 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 25 = (if (25 : Fin (24+24)) = 31 then d7 h else 0) + (if (25 : Fin (24+24)) = 47 then o7 h else 0) + (if (25 : Fin (24+24)) = 8 then -u7 h else 0) + (if (25 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 25 (Corr_row_31 h 25) (Corrp_row_31 h 25) (correction_products_31 h 25)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 25 = ZPN209.litN h (s h) 7 1 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 1).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 25 = (extra h 7 1).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_26 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 26 = (if (26 : Fin (24+24)) = 31 then d7 h else 0) + (if (26 : Fin (24+24)) = 47 then o7 h else 0) + (if (26 : Fin (24+24)) = 8 then -u7 h else 0) + (if (26 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 26 (Corr_row_31 h 26) (Corrp_row_31 h 26) (correction_products_31 h 26)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 26 = ZPN209.litN h (s h) 7 2 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 2).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 26 = (extra h 7 2).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_27 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 27 = (if (27 : Fin (24+24)) = 31 then d7 h else 0) + (if (27 : Fin (24+24)) = 47 then o7 h else 0) + (if (27 : Fin (24+24)) = 8 then -u7 h else 0) + (if (27 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 27 (Corr_row_31 h 27) (Corrp_row_31 h 27) (correction_products_31 h 27)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 27 = ZPN209.litN h (s h) 7 3 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 3).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 27 = (extra h 7 3).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_28 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 28 = (if (28 : Fin (24+24)) = 31 then d7 h else 0) + (if (28 : Fin (24+24)) = 47 then o7 h else 0) + (if (28 : Fin (24+24)) = 8 then -u7 h else 0) + (if (28 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 28 (Corr_row_31 h 28) (Corrp_row_31 h 28) (correction_products_31 h 28)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 28 = ZPN209.litN h (s h) 7 4 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 4).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 28 = (extra h 7 4).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_29 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 29 = (if (29 : Fin (24+24)) = 31 then d7 h else 0) + (if (29 : Fin (24+24)) = 47 then o7 h else 0) + (if (29 : Fin (24+24)) = 8 then -u7 h else 0) + (if (29 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 29 (Corr_row_31 h 29) (Corrp_row_31 h 29) (correction_products_31 h 29)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 29 = ZPN209.litN h (s h) 7 5 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 5).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 29 = (extra h 7 5).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_30 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 30 = (if (30 : Fin (24+24)) = 31 then d7 h else 0) + (if (30 : Fin (24+24)) = 47 then o7 h else 0) + (if (30 : Fin (24+24)) = 8 then -u7 h else 0) + (if (30 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 30 (Corr_row_31 h 30) (Corrp_row_31 h 30) (correction_products_31 h 30)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 30 = ZPN209.litN h (s h) 7 6 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 6).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 30 = (extra h 7 6).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_31 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 31 = (if (31 : Fin (24+24)) = 31 then d7 h else 0) + (if (31 : Fin (24+24)) = 47 then o7 h else 0) + (if (31 : Fin (24+24)) = 8 then -u7 h else 0) + (if (31 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 31 (Corr_row_31 h 31) (Corrp_row_31 h 31) (correction_products_31 h 31)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 31 = ZPN209.litN h (s h) 7 7 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 7).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 31 = (extra h 7 7).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring
  all_goals
    have hc : (p h : ℂ) * (q h : ℂ)⁻¹ ^ 2 * 4 =
        ((p h * (q h)⁻¹ ^ 2 * 4 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hc]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    <;> ring

theorem H_value_31_32 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 32 = (if (32 : Fin (24+24)) = 31 then d7 h else 0) + (if (32 : Fin (24+24)) = 47 then o7 h else 0) + (if (32 : Fin (24+24)) = 8 then -u7 h else 0) + (if (32 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 32 (Corr_row_31 h 32) (Corrp_row_31 h 32) (correction_products_31 h 32)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 32 = ZPN209.litN h (s h) 7 8 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 8).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 32 = (extra h 7 8).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_33 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 33 = (if (33 : Fin (24+24)) = 31 then d7 h else 0) + (if (33 : Fin (24+24)) = 47 then o7 h else 0) + (if (33 : Fin (24+24)) = 8 then -u7 h else 0) + (if (33 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 33 (Corr_row_31 h 33) (Corrp_row_31 h 33) (correction_products_31 h 33)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 33 = ZPN209.litN h (s h) 7 9 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 9).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 33 = (extra h 7 9).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_34 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 34 = (if (34 : Fin (24+24)) = 31 then d7 h else 0) + (if (34 : Fin (24+24)) = 47 then o7 h else 0) + (if (34 : Fin (24+24)) = 8 then -u7 h else 0) + (if (34 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 34 (Corr_row_31 h 34) (Corrp_row_31 h 34) (correction_products_31 h 34)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 34 = ZPN209.litN h (s h) 7 10 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 10).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 34 = (extra h 7 10).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_35 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 35 = (if (35 : Fin (24+24)) = 31 then d7 h else 0) + (if (35 : Fin (24+24)) = 47 then o7 h else 0) + (if (35 : Fin (24+24)) = 8 then -u7 h else 0) + (if (35 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 35 (Corr_row_31 h 35) (Corrp_row_31 h 35) (correction_products_31 h 35)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 35 = ZPN209.litN h (s h) 7 11 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 11).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 35 = (extra h 7 11).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_36 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 36 = (if (36 : Fin (24+24)) = 31 then d7 h else 0) + (if (36 : Fin (24+24)) = 47 then o7 h else 0) + (if (36 : Fin (24+24)) = 8 then -u7 h else 0) + (if (36 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 36 (Corr_row_31 h 36) (Corrp_row_31 h 36) (correction_products_31 h 36)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 36 = ZPN209.litN h (s h) 7 12 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 12).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 36 = (extra h 7 12).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_37 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 37 = (if (37 : Fin (24+24)) = 31 then d7 h else 0) + (if (37 : Fin (24+24)) = 47 then o7 h else 0) + (if (37 : Fin (24+24)) = 8 then -u7 h else 0) + (if (37 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 37 (Corr_row_31 h 37) (Corrp_row_31 h 37) (correction_products_31 h 37)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 37 = ZPN209.litN h (s h) 7 13 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 13).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 37 = (extra h 7 13).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_38 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 38 = (if (38 : Fin (24+24)) = 31 then d7 h else 0) + (if (38 : Fin (24+24)) = 47 then o7 h else 0) + (if (38 : Fin (24+24)) = 8 then -u7 h else 0) + (if (38 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 38 (Corr_row_31 h 38) (Corrp_row_31 h 38) (correction_products_31 h 38)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 38 = ZPN209.litN h (s h) 7 14 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 14).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 38 = (extra h 7 14).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_39 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 39 = (if (39 : Fin (24+24)) = 31 then d7 h else 0) + (if (39 : Fin (24+24)) = 47 then o7 h else 0) + (if (39 : Fin (24+24)) = 8 then -u7 h else 0) + (if (39 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 39 (Corr_row_31 h 39) (Corrp_row_31 h 39) (correction_products_31 h 39)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 39 = ZPN209.litN h (s h) 7 15 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 15).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 39 = (extra h 7 15).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_40 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 40 = (if (40 : Fin (24+24)) = 31 then d7 h else 0) + (if (40 : Fin (24+24)) = 47 then o7 h else 0) + (if (40 : Fin (24+24)) = 8 then -u7 h else 0) + (if (40 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 40 (Corr_row_31 h 40) (Corrp_row_31 h 40) (correction_products_31 h 40)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 40 = ZPN209.litN h (s h) 7 16 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 16).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 40 = (extra h 7 16).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_41 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 41 = (if (41 : Fin (24+24)) = 31 then d7 h else 0) + (if (41 : Fin (24+24)) = 47 then o7 h else 0) + (if (41 : Fin (24+24)) = 8 then -u7 h else 0) + (if (41 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 41 (Corr_row_31 h 41) (Corrp_row_31 h 41) (correction_products_31 h 41)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 41 = ZPN209.litN h (s h) 7 17 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 17).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 41 = (extra h 7 17).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_42 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 42 = (if (42 : Fin (24+24)) = 31 then d7 h else 0) + (if (42 : Fin (24+24)) = 47 then o7 h else 0) + (if (42 : Fin (24+24)) = 8 then -u7 h else 0) + (if (42 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 42 (Corr_row_31 h 42) (Corrp_row_31 h 42) (correction_products_31 h 42)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 42 = ZPN209.litN h (s h) 7 18 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 18).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 42 = (extra h 7 18).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_43 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 43 = (if (43 : Fin (24+24)) = 31 then d7 h else 0) + (if (43 : Fin (24+24)) = 47 then o7 h else 0) + (if (43 : Fin (24+24)) = 8 then -u7 h else 0) + (if (43 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 43 (Corr_row_31 h 43) (Corrp_row_31 h 43) (correction_products_31 h 43)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 43 = ZPN209.litN h (s h) 7 19 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 19).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 43 = (extra h 7 19).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_44 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 44 = (if (44 : Fin (24+24)) = 31 then d7 h else 0) + (if (44 : Fin (24+24)) = 47 then o7 h else 0) + (if (44 : Fin (24+24)) = 8 then -u7 h else 0) + (if (44 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 44 (Corr_row_31 h 44) (Corrp_row_31 h 44) (correction_products_31 h 44)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 44 = ZPN209.litN h (s h) 7 20 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 20).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 44 = (extra h 7 20).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_45 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 45 = (if (45 : Fin (24+24)) = 31 then d7 h else 0) + (if (45 : Fin (24+24)) = 47 then o7 h else 0) + (if (45 : Fin (24+24)) = 8 then -u7 h else 0) + (if (45 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 45 (Corr_row_31 h 45) (Corrp_row_31 h 45) (correction_products_31 h 45)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 45 = ZPN209.litN h (s h) 7 21 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 21).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 45 = (extra h 7 21).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_46 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 46 = (if (46 : Fin (24+24)) = 31 then d7 h else 0) + (if (46 : Fin (24+24)) = 47 then o7 h else 0) + (if (46 : Fin (24+24)) = 8 then -u7 h else 0) + (if (46 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 46 (Corr_row_31 h 46) (Corrp_row_31 h 46) (correction_products_31 h 46)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 46 = ZPN209.litN h (s h) 7 22 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 22).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 46 = (extra h 7 22).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_value_31_47 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 31 47 = (if (47 : Fin (24+24)) = 31 then d7 h else 0) + (if (47 : Fin (24+24)) = 47 then o7 h else 0) + (if (47 : Fin (24+24)) = 8 then -u7 h else 0) + (if (47 : Fin (24+24)) = 22 then -3 * α else 0) := by
  rw [H_entry h hh0 hh1 31 47 (Corr_row_31 h 47) (Corrp_row_31 h 47) (correction_products_31 h 47)]
  rw [mode_square_row_31, lambda_row_31]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 31 47 = ZPN209.litN h (s h) 7 23 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 7 23).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 31 47 = (extra h 7 23).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_7, GL_entry_7, LL_entry_7, L_row_7, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> ring

theorem H_row_31 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (j : Fin (24+24)) : H h 31 j = (if j = 31 then d7 h else 0) + (if j = 47 then o7 h else 0) + (if j = 8 then -u7 h else 0) + (if j = 22 then -3 * α else 0) := by
  fin_cases j
  · exact H_value_31_0 h hh0 hh1
  · exact H_value_31_1 h hh0 hh1
  · exact H_value_31_2 h hh0 hh1
  · exact H_value_31_3 h hh0 hh1
  · exact H_value_31_4 h hh0 hh1
  · exact H_value_31_5 h hh0 hh1
  · exact H_value_31_6 h hh0 hh1
  · exact H_value_31_7 h hh0 hh1
  · exact H_value_31_8 h hh0 hh1
  · exact H_value_31_9 h hh0 hh1
  · exact H_value_31_10 h hh0 hh1
  · exact H_value_31_11 h hh0 hh1
  · exact H_value_31_12 h hh0 hh1
  · exact H_value_31_13 h hh0 hh1
  · exact H_value_31_14 h hh0 hh1
  · exact H_value_31_15 h hh0 hh1
  · exact H_value_31_16 h hh0 hh1
  · exact H_value_31_17 h hh0 hh1
  · exact H_value_31_18 h hh0 hh1
  · exact H_value_31_19 h hh0 hh1
  · exact H_value_31_20 h hh0 hh1
  · exact H_value_31_21 h hh0 hh1
  · exact H_value_31_22 h hh0 hh1
  · exact H_value_31_23 h hh0 hh1
  · exact H_value_31_24 h hh0 hh1
  · exact H_value_31_25 h hh0 hh1
  · exact H_value_31_26 h hh0 hh1
  · exact H_value_31_27 h hh0 hh1
  · exact H_value_31_28 h hh0 hh1
  · exact H_value_31_29 h hh0 hh1
  · exact H_value_31_30 h hh0 hh1
  · exact H_value_31_31 h hh0 hh1
  · exact H_value_31_32 h hh0 hh1
  · exact H_value_31_33 h hh0 hh1
  · exact H_value_31_34 h hh0 hh1
  · exact H_value_31_35 h hh0 hh1
  · exact H_value_31_36 h hh0 hh1
  · exact H_value_31_37 h hh0 hh1
  · exact H_value_31_38 h hh0 hh1
  · exact H_value_31_39 h hh0 hh1
  · exact H_value_31_40 h hh0 hh1
  · exact H_value_31_41 h hh0 hh1
  · exact H_value_31_42 h hh0 hh1
  · exact H_value_31_43 h hh0 hh1
  · exact H_value_31_44 h hh0 hh1
  · exact H_value_31_45 h hh0 hh1
  · exact H_value_31_46 h hh0 hh1
  · exact H_value_31_47 h hh0 hh1





theorem physical_7_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 0 = μ z * H (2*z/(1+z^2)) 7 0 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_0, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 1 = μ z * H (2*z/(1+z^2)) 7 1 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_1, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 2 = μ z * H (2*z/(1+z^2)) 7 2 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_2, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 3 = μ z * H (2*z/(1+z^2)) 7 3 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_3, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 4 = μ z * H (2*z/(1+z^2)) 7 4 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_4, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 5 = μ z * H (2*z/(1+z^2)) 7 5 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_5, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 6 = μ z * H (2*z/(1+z^2)) 7 6 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_6, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 7 = μ z * H (2*z/(1+z^2)) 7 7 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_7, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]
  exact scalar_7_7 z hz0 hz1

theorem physical_7_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 8 = μ z * H (2*z/(1+z^2)) 7 8 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_8, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 9 = μ z * H (2*z/(1+z^2)) 7 9 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_9, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 10 = μ z * H (2*z/(1+z^2)) 7 10 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_10, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 11 = μ z * H (2*z/(1+z^2)) 7 11 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_11, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 12 = μ z * H (2*z/(1+z^2)) 7 12 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_12, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 13 = μ z * H (2*z/(1+z^2)) 7 13 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_13, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 14 = μ z * H (2*z/(1+z^2)) 7 14 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_14, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 15 = μ z * H (2*z/(1+z^2)) 7 15 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_15, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 16 = μ z * H (2*z/(1+z^2)) 7 16 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_16, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 17 = μ z * H (2*z/(1+z^2)) 7 17 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_17, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 18 = μ z * H (2*z/(1+z^2)) 7 18 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_18, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 19 = μ z * H (2*z/(1+z^2)) 7 19 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_19, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 20 = μ z * H (2*z/(1+z^2)) 7 20 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_20, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 21 = μ z * H (2*z/(1+z^2)) 7 21 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_21, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 22 = μ z * H (2*z/(1+z^2)) 7 22 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_22, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 23 = μ z * H (2*z/(1+z^2)) 7 23 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_23, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]
  exact scalar_7_23 z hz0 hz1

theorem physical_7_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 24 = μ z * H (2*z/(1+z^2)) 7 24 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_24, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 25 = μ z * H (2*z/(1+z^2)) 7 25 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_25, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 26 = μ z * H (2*z/(1+z^2)) 7 26 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_26, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 27 = μ z * H (2*z/(1+z^2)) 7 27 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_27, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 28 = μ z * H (2*z/(1+z^2)) 7 28 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_28, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 29 = μ z * H (2*z/(1+z^2)) 7 29 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_29, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 30 = μ z * H (2*z/(1+z^2)) 7 30 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_30, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 31 = μ z * H (2*z/(1+z^2)) 7 31 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_31, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 32 = μ z * H (2*z/(1+z^2)) 7 32 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_32, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]
  exact scalar_7_32 z hz0 hz1

theorem physical_7_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 33 = μ z * H (2*z/(1+z^2)) 7 33 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_33, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 34 = μ z * H (2*z/(1+z^2)) 7 34 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_34, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 35 = μ z * H (2*z/(1+z^2)) 7 35 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_35, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 36 = μ z * H (2*z/(1+z^2)) 7 36 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_36, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 37 = μ z * H (2*z/(1+z^2)) 7 37 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_37, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 38 = μ z * H (2*z/(1+z^2)) 7 38 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_38, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 39 = μ z * H (2*z/(1+z^2)) 7 39 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_39, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 40 = μ z * H (2*z/(1+z^2)) 7 40 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_40, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 41 = μ z * H (2*z/(1+z^2)) 7 41 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_41, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 42 = μ z * H (2*z/(1+z^2)) 7 42 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_42, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 43 = μ z * H (2*z/(1+z^2)) 7 43 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_43, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 44 = μ z * H (2*z/(1+z^2)) 7 44 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_44, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 45 = μ z * H (2*z/(1+z^2)) 7 45 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_45, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_7_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 46 = μ z * H (2*z/(1+z^2)) 7 46 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_46, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]
  exact scalar_7_46 z hz0 hz1

theorem physical_7_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 7 47 = μ z * H (2*z/(1+z^2)) 7 47 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_7_47, H_row_7 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 0 = μ z * H (2*z/(1+z^2)) 31 0 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_0, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 1 = μ z * H (2*z/(1+z^2)) 31 1 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_1, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 2 = μ z * H (2*z/(1+z^2)) 31 2 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_2, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 3 = μ z * H (2*z/(1+z^2)) 31 3 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_3, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 4 = μ z * H (2*z/(1+z^2)) 31 4 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_4, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 5 = μ z * H (2*z/(1+z^2)) 31 5 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_5, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 6 = μ z * H (2*z/(1+z^2)) 31 6 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_6, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 7 = μ z * H (2*z/(1+z^2)) 31 7 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_7, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 8 = μ z * H (2*z/(1+z^2)) 31 8 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_8, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]
  exact scalar_31_8 z hz0 hz1

theorem physical_31_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 9 = μ z * H (2*z/(1+z^2)) 31 9 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_9, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 10 = μ z * H (2*z/(1+z^2)) 31 10 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_10, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 11 = μ z * H (2*z/(1+z^2)) 31 11 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_11, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 12 = μ z * H (2*z/(1+z^2)) 31 12 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_12, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 13 = μ z * H (2*z/(1+z^2)) 31 13 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_13, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 14 = μ z * H (2*z/(1+z^2)) 31 14 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_14, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 15 = μ z * H (2*z/(1+z^2)) 31 15 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_15, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 16 = μ z * H (2*z/(1+z^2)) 31 16 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_16, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 17 = μ z * H (2*z/(1+z^2)) 31 17 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_17, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 18 = μ z * H (2*z/(1+z^2)) 31 18 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_18, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 19 = μ z * H (2*z/(1+z^2)) 31 19 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_19, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 20 = μ z * H (2*z/(1+z^2)) 31 20 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_20, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 21 = μ z * H (2*z/(1+z^2)) 31 21 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_21, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 22 = μ z * H (2*z/(1+z^2)) 31 22 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_22, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]
  exact scalar_31_22 z hz0 hz1

theorem physical_31_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 23 = μ z * H (2*z/(1+z^2)) 31 23 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_23, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 24 = μ z * H (2*z/(1+z^2)) 31 24 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_24, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 25 = μ z * H (2*z/(1+z^2)) 31 25 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_25, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 26 = μ z * H (2*z/(1+z^2)) 31 26 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_26, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 27 = μ z * H (2*z/(1+z^2)) 31 27 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_27, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 28 = μ z * H (2*z/(1+z^2)) 31 28 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_28, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 29 = μ z * H (2*z/(1+z^2)) 31 29 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_29, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 30 = μ z * H (2*z/(1+z^2)) 31 30 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_30, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 31 = μ z * H (2*z/(1+z^2)) 31 31 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_31, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]
  exact scalar_31_31 z hz0 hz1

theorem physical_31_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 32 = μ z * H (2*z/(1+z^2)) 31 32 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_32, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 33 = μ z * H (2*z/(1+z^2)) 31 33 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_33, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 34 = μ z * H (2*z/(1+z^2)) 31 34 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_34, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 35 = μ z * H (2*z/(1+z^2)) 31 35 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_35, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 36 = μ z * H (2*z/(1+z^2)) 31 36 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_36, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 37 = μ z * H (2*z/(1+z^2)) 31 37 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_37, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 38 = μ z * H (2*z/(1+z^2)) 31 38 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_38, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 39 = μ z * H (2*z/(1+z^2)) 31 39 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_39, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 40 = μ z * H (2*z/(1+z^2)) 31 40 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_40, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 41 = μ z * H (2*z/(1+z^2)) 31 41 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_41, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 42 = μ z * H (2*z/(1+z^2)) 31 42 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_42, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 43 = μ z * H (2*z/(1+z^2)) 31 43 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_43, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 44 = μ z * H (2*z/(1+z^2)) 31 44 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_44, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 45 = μ z * H (2*z/(1+z^2)) 31 45 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_45, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 46 = μ z * H (2*z/(1+z^2)) 31 46 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_46, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]


theorem physical_31_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : Q z 31 47 = μ z * H (2*z/(1+z^2)) 31 47 := by
  obtain ⟨hh0, hh1, _, _, _⟩ := chart z hz0 hz1
  rw [Q_31_47, H_row_31 _ hh0 hh1]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, if_true, if_false, zero_add, add_zero, mul_zero]
  exact scalar_31_47 z hz0 hz1


theorem literal_unit557_row_07
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 7 ∨ i.val = 31) :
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
  · have ei : i = (7 : Fin (24+24)) := Fin.ext hi
    subst i
    fin_cases j
    · exact physical_7_0 z hz0 hz1
    · exact physical_7_1 z hz0 hz1
    · exact physical_7_2 z hz0 hz1
    · exact physical_7_3 z hz0 hz1
    · exact physical_7_4 z hz0 hz1
    · exact physical_7_5 z hz0 hz1
    · exact physical_7_6 z hz0 hz1
    · exact physical_7_7 z hz0 hz1
    · exact physical_7_8 z hz0 hz1
    · exact physical_7_9 z hz0 hz1
    · exact physical_7_10 z hz0 hz1
    · exact physical_7_11 z hz0 hz1
    · exact physical_7_12 z hz0 hz1
    · exact physical_7_13 z hz0 hz1
    · exact physical_7_14 z hz0 hz1
    · exact physical_7_15 z hz0 hz1
    · exact physical_7_16 z hz0 hz1
    · exact physical_7_17 z hz0 hz1
    · exact physical_7_18 z hz0 hz1
    · exact physical_7_19 z hz0 hz1
    · exact physical_7_20 z hz0 hz1
    · exact physical_7_21 z hz0 hz1
    · exact physical_7_22 z hz0 hz1
    · exact physical_7_23 z hz0 hz1
    · exact physical_7_24 z hz0 hz1
    · exact physical_7_25 z hz0 hz1
    · exact physical_7_26 z hz0 hz1
    · exact physical_7_27 z hz0 hz1
    · exact physical_7_28 z hz0 hz1
    · exact physical_7_29 z hz0 hz1
    · exact physical_7_30 z hz0 hz1
    · exact physical_7_31 z hz0 hz1
    · exact physical_7_32 z hz0 hz1
    · exact physical_7_33 z hz0 hz1
    · exact physical_7_34 z hz0 hz1
    · exact physical_7_35 z hz0 hz1
    · exact physical_7_36 z hz0 hz1
    · exact physical_7_37 z hz0 hz1
    · exact physical_7_38 z hz0 hz1
    · exact physical_7_39 z hz0 hz1
    · exact physical_7_40 z hz0 hz1
    · exact physical_7_41 z hz0 hz1
    · exact physical_7_42 z hz0 hz1
    · exact physical_7_43 z hz0 hz1
    · exact physical_7_44 z hz0 hz1
    · exact physical_7_45 z hz0 hz1
    · exact physical_7_46 z hz0 hz1
    · exact physical_7_47 z hz0 hz1
  · have ei : i = (31 : Fin (24+24)) := Fin.ext hi
    subst i
    fin_cases j
    · exact physical_31_0 z hz0 hz1
    · exact physical_31_1 z hz0 hz1
    · exact physical_31_2 z hz0 hz1
    · exact physical_31_3 z hz0 hz1
    · exact physical_31_4 z hz0 hz1
    · exact physical_31_5 z hz0 hz1
    · exact physical_31_6 z hz0 hz1
    · exact physical_31_7 z hz0 hz1
    · exact physical_31_8 z hz0 hz1
    · exact physical_31_9 z hz0 hz1
    · exact physical_31_10 z hz0 hz1
    · exact physical_31_11 z hz0 hz1
    · exact physical_31_12 z hz0 hz1
    · exact physical_31_13 z hz0 hz1
    · exact physical_31_14 z hz0 hz1
    · exact physical_31_15 z hz0 hz1
    · exact physical_31_16 z hz0 hz1
    · exact physical_31_17 z hz0 hz1
    · exact physical_31_18 z hz0 hz1
    · exact physical_31_19 z hz0 hz1
    · exact physical_31_20 z hz0 hz1
    · exact physical_31_21 z hz0 hz1
    · exact physical_31_22 z hz0 hz1
    · exact physical_31_23 z hz0 hz1
    · exact physical_31_24 z hz0 hz1
    · exact physical_31_25 z hz0 hz1
    · exact physical_31_26 z hz0 hz1
    · exact physical_31_27 z hz0 hz1
    · exact physical_31_28 z hz0 hz1
    · exact physical_31_29 z hz0 hz1
    · exact physical_31_30 z hz0 hz1
    · exact physical_31_31 z hz0 hz1
    · exact physical_31_32 z hz0 hz1
    · exact physical_31_33 z hz0 hz1
    · exact physical_31_34 z hz0 hz1
    · exact physical_31_35 z hz0 hz1
    · exact physical_31_36 z hz0 hz1
    · exact physical_31_37 z hz0 hz1
    · exact physical_31_38 z hz0 hz1
    · exact physical_31_39 z hz0 hz1
    · exact physical_31_40 z hz0 hz1
    · exact physical_31_41 z hz0 hz1
    · exact physical_31_42 z hz0 hz1
    · exact physical_31_43 z hz0 hz1
    · exact physical_31_44 z hz0 hz1
    · exact physical_31_45 z hz0 hz1
    · exact physical_31_46 z hz0 hz1
    · exact physical_31_47 z hz0 hz1

end CPhysUnit557Rows06_07Clearing272
