import CPhysUnit557Rows08_09Products272

import CPhysUnit557Rows08_09Scalar272

open KWCPhys363

open scoped Matrix BigOperators

set_option autoImplicit false
open CPhysUnit557Rows08_09Clearing272
namespace CPhysUnit557Row08Completion280

theorem cast_pq (h : ℝ) : (p h : ℂ) * (q h : ℂ)⁻¹ ^ 2 * 4 =
    ((p h * (q h)⁻¹ ^ 2 * 4 : ℝ) : ℂ) := by
  push_cast
  rfl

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

theorem GL_entry_8 (j : Fin 24) : (G * L) 8 j = (if j = 8 then -1 else 0) + (if j = 22 then 1 else 0) := GL_row_8 j

theorem LL_entry_8 (j : Fin 24) : (L * L) 8 j = (if j = 8 then -1 else 0) := LL_row_8 j

theorem H_value_8_0 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 0 = (if (0 : Fin (24+24)) = 8 then d7 h else 0) + (if (0 : Fin (24+24)) = 22 then u7 h else 0) + (if (0 : Fin (24+24)) = 31 then o7 h else 0) + (if (0 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 0 (Corr_row_8 h 0) (Corrp_row_8 h 0) (correction_products_8 h 0)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 0 = ZPN209.litN h (s h) 8 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 0).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 0 = (extra h 8 0).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_1 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 1 = (if (1 : Fin (24+24)) = 8 then d7 h else 0) + (if (1 : Fin (24+24)) = 22 then u7 h else 0) + (if (1 : Fin (24+24)) = 31 then o7 h else 0) + (if (1 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 1 (Corr_row_8 h 1) (Corrp_row_8 h 1) (correction_products_8 h 1)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 1 = ZPN209.litN h (s h) 8 1 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 1).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 1 = (extra h 8 1).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_2 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 2 = (if (2 : Fin (24+24)) = 8 then d7 h else 0) + (if (2 : Fin (24+24)) = 22 then u7 h else 0) + (if (2 : Fin (24+24)) = 31 then o7 h else 0) + (if (2 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 2 (Corr_row_8 h 2) (Corrp_row_8 h 2) (correction_products_8 h 2)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 2 = ZPN209.litN h (s h) 8 2 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 2).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 2 = (extra h 8 2).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_3 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 3 = (if (3 : Fin (24+24)) = 8 then d7 h else 0) + (if (3 : Fin (24+24)) = 22 then u7 h else 0) + (if (3 : Fin (24+24)) = 31 then o7 h else 0) + (if (3 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 3 (Corr_row_8 h 3) (Corrp_row_8 h 3) (correction_products_8 h 3)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 3 = ZPN209.litN h (s h) 8 3 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 3).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 3 = (extra h 8 3).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_4 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 4 = (if (4 : Fin (24+24)) = 8 then d7 h else 0) + (if (4 : Fin (24+24)) = 22 then u7 h else 0) + (if (4 : Fin (24+24)) = 31 then o7 h else 0) + (if (4 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 4 (Corr_row_8 h 4) (Corrp_row_8 h 4) (correction_products_8 h 4)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 4 = ZPN209.litN h (s h) 8 4 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 4).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 4 = (extra h 8 4).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_5 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 5 = (if (5 : Fin (24+24)) = 8 then d7 h else 0) + (if (5 : Fin (24+24)) = 22 then u7 h else 0) + (if (5 : Fin (24+24)) = 31 then o7 h else 0) + (if (5 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 5 (Corr_row_8 h 5) (Corrp_row_8 h 5) (correction_products_8 h 5)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 5 = ZPN209.litN h (s h) 8 5 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 5).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 5 = (extra h 8 5).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_6 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 6 = (if (6 : Fin (24+24)) = 8 then d7 h else 0) + (if (6 : Fin (24+24)) = 22 then u7 h else 0) + (if (6 : Fin (24+24)) = 31 then o7 h else 0) + (if (6 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 6 (Corr_row_8 h 6) (Corrp_row_8 h 6) (correction_products_8 h 6)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 6 = ZPN209.litN h (s h) 8 6 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 6).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 6 = (extra h 8 6).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_7 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 7 = (if (7 : Fin (24+24)) = 8 then d7 h else 0) + (if (7 : Fin (24+24)) = 22 then u7 h else 0) + (if (7 : Fin (24+24)) = 31 then o7 h else 0) + (if (7 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 7 (Corr_row_8 h 7) (Corrp_row_8 h 7) (correction_products_8 h 7)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 7 = ZPN209.litN h (s h) 8 7 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 7).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 7 = (extra h 8 7).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_8 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 8 = (if (8 : Fin (24+24)) = 8 then d7 h else 0) + (if (8 : Fin (24+24)) = 22 then u7 h else 0) + (if (8 : Fin (24+24)) = 31 then o7 h else 0) + (if (8 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 8 (Corr_row_8 h 8) (Corrp_row_8 h 8) (correction_products_8 h 8)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 8 = ZPN209.litN h (s h) 8 8 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 8).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 8 = (extra h 8 8).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring
  all_goals
    rw [cast_pq h]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    <;> ring

theorem H_value_8_9 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 9 = (if (9 : Fin (24+24)) = 8 then d7 h else 0) + (if (9 : Fin (24+24)) = 22 then u7 h else 0) + (if (9 : Fin (24+24)) = 31 then o7 h else 0) + (if (9 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 9 (Corr_row_8 h 9) (Corrp_row_8 h 9) (correction_products_8 h 9)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 9 = ZPN209.litN h (s h) 8 9 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 9).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 9 = (extra h 8 9).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_10 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 10 = (if (10 : Fin (24+24)) = 8 then d7 h else 0) + (if (10 : Fin (24+24)) = 22 then u7 h else 0) + (if (10 : Fin (24+24)) = 31 then o7 h else 0) + (if (10 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 10 (Corr_row_8 h 10) (Corrp_row_8 h 10) (correction_products_8 h 10)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 10 = ZPN209.litN h (s h) 8 10 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 10).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 10 = (extra h 8 10).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_11 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 11 = (if (11 : Fin (24+24)) = 8 then d7 h else 0) + (if (11 : Fin (24+24)) = 22 then u7 h else 0) + (if (11 : Fin (24+24)) = 31 then o7 h else 0) + (if (11 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 11 (Corr_row_8 h 11) (Corrp_row_8 h 11) (correction_products_8 h 11)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 11 = ZPN209.litN h (s h) 8 11 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 11).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 11 = (extra h 8 11).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_12 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 12 = (if (12 : Fin (24+24)) = 8 then d7 h else 0) + (if (12 : Fin (24+24)) = 22 then u7 h else 0) + (if (12 : Fin (24+24)) = 31 then o7 h else 0) + (if (12 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 12 (Corr_row_8 h 12) (Corrp_row_8 h 12) (correction_products_8 h 12)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 12 = ZPN209.litN h (s h) 8 12 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 12).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 12 = (extra h 8 12).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_13 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 13 = (if (13 : Fin (24+24)) = 8 then d7 h else 0) + (if (13 : Fin (24+24)) = 22 then u7 h else 0) + (if (13 : Fin (24+24)) = 31 then o7 h else 0) + (if (13 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 13 (Corr_row_8 h 13) (Corrp_row_8 h 13) (correction_products_8 h 13)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 13 = ZPN209.litN h (s h) 8 13 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 13).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 13 = (extra h 8 13).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_14 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 14 = (if (14 : Fin (24+24)) = 8 then d7 h else 0) + (if (14 : Fin (24+24)) = 22 then u7 h else 0) + (if (14 : Fin (24+24)) = 31 then o7 h else 0) + (if (14 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 14 (Corr_row_8 h 14) (Corrp_row_8 h 14) (correction_products_8 h 14)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 14 = ZPN209.litN h (s h) 8 14 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 14).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 14 = (extra h 8 14).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_15 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 15 = (if (15 : Fin (24+24)) = 8 then d7 h else 0) + (if (15 : Fin (24+24)) = 22 then u7 h else 0) + (if (15 : Fin (24+24)) = 31 then o7 h else 0) + (if (15 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 15 (Corr_row_8 h 15) (Corrp_row_8 h 15) (correction_products_8 h 15)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 15 = ZPN209.litN h (s h) 8 15 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 15).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 15 = (extra h 8 15).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_16 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 16 = (if (16 : Fin (24+24)) = 8 then d7 h else 0) + (if (16 : Fin (24+24)) = 22 then u7 h else 0) + (if (16 : Fin (24+24)) = 31 then o7 h else 0) + (if (16 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 16 (Corr_row_8 h 16) (Corrp_row_8 h 16) (correction_products_8 h 16)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 16 = ZPN209.litN h (s h) 8 16 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 16).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 16 = (extra h 8 16).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_17 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 17 = (if (17 : Fin (24+24)) = 8 then d7 h else 0) + (if (17 : Fin (24+24)) = 22 then u7 h else 0) + (if (17 : Fin (24+24)) = 31 then o7 h else 0) + (if (17 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 17 (Corr_row_8 h 17) (Corrp_row_8 h 17) (correction_products_8 h 17)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 17 = ZPN209.litN h (s h) 8 17 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 17).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 17 = (extra h 8 17).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_18 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 18 = (if (18 : Fin (24+24)) = 8 then d7 h else 0) + (if (18 : Fin (24+24)) = 22 then u7 h else 0) + (if (18 : Fin (24+24)) = 31 then o7 h else 0) + (if (18 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 18 (Corr_row_8 h 18) (Corrp_row_8 h 18) (correction_products_8 h 18)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 18 = ZPN209.litN h (s h) 8 18 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 18).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 18 = (extra h 8 18).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_19 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 19 = (if (19 : Fin (24+24)) = 8 then d7 h else 0) + (if (19 : Fin (24+24)) = 22 then u7 h else 0) + (if (19 : Fin (24+24)) = 31 then o7 h else 0) + (if (19 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 19 (Corr_row_8 h 19) (Corrp_row_8 h 19) (correction_products_8 h 19)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 19 = ZPN209.litN h (s h) 8 19 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 19).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 19 = (extra h 8 19).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_20 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 20 = (if (20 : Fin (24+24)) = 8 then d7 h else 0) + (if (20 : Fin (24+24)) = 22 then u7 h else 0) + (if (20 : Fin (24+24)) = 31 then o7 h else 0) + (if (20 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 20 (Corr_row_8 h 20) (Corrp_row_8 h 20) (correction_products_8 h 20)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 20 = ZPN209.litN h (s h) 8 20 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 20).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 20 = (extra h 8 20).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_21 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 21 = (if (21 : Fin (24+24)) = 8 then d7 h else 0) + (if (21 : Fin (24+24)) = 22 then u7 h else 0) + (if (21 : Fin (24+24)) = 31 then o7 h else 0) + (if (21 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 21 (Corr_row_8 h 21) (Corrp_row_8 h 21) (correction_products_8 h 21)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 21 = ZPN209.litN h (s h) 8 21 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 21).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 21 = (extra h 8 21).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_22 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 22 = (if (22 : Fin (24+24)) = 8 then d7 h else 0) + (if (22 : Fin (24+24)) = 22 then u7 h else 0) + (if (22 : Fin (24+24)) = 31 then o7 h else 0) + (if (22 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 22 (Corr_row_8 h 22) (Corrp_row_8 h 22) (correction_products_8 h 22)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 22 = ZPN209.litN h (s h) 8 22 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 22).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 22 = (extra h 8 22).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_23 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 23 = (if (23 : Fin (24+24)) = 8 then d7 h else 0) + (if (23 : Fin (24+24)) = 22 then u7 h else 0) + (if (23 : Fin (24+24)) = 31 then o7 h else 0) + (if (23 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 23 (Corr_row_8 h 23) (Corrp_row_8 h 23) (correction_products_8 h 23)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 23 = ZPN209.litN h (s h) 8 23 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 23).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 23 = (extra h 8 23).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_24 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 24 = (if (24 : Fin (24+24)) = 8 then d7 h else 0) + (if (24 : Fin (24+24)) = 22 then u7 h else 0) + (if (24 : Fin (24+24)) = 31 then o7 h else 0) + (if (24 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 24 (Corr_row_8 h 24) (Corrp_row_8 h 24) (correction_products_8 h 24)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 24 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 0).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 24 = -(extra h 8 0).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_25 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 25 = (if (25 : Fin (24+24)) = 8 then d7 h else 0) + (if (25 : Fin (24+24)) = 22 then u7 h else 0) + (if (25 : Fin (24+24)) = 31 then o7 h else 0) + (if (25 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 25 (Corr_row_8 h 25) (Corrp_row_8 h 25) (correction_products_8 h 25)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 25 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 1).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 25 = -(extra h 8 1).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_26 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 26 = (if (26 : Fin (24+24)) = 8 then d7 h else 0) + (if (26 : Fin (24+24)) = 22 then u7 h else 0) + (if (26 : Fin (24+24)) = 31 then o7 h else 0) + (if (26 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 26 (Corr_row_8 h 26) (Corrp_row_8 h 26) (correction_products_8 h 26)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 26 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 2).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 26 = -(extra h 8 2).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_27 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 27 = (if (27 : Fin (24+24)) = 8 then d7 h else 0) + (if (27 : Fin (24+24)) = 22 then u7 h else 0) + (if (27 : Fin (24+24)) = 31 then o7 h else 0) + (if (27 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 27 (Corr_row_8 h 27) (Corrp_row_8 h 27) (correction_products_8 h 27)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 27 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 3).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 27 = -(extra h 8 3).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_28 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 28 = (if (28 : Fin (24+24)) = 8 then d7 h else 0) + (if (28 : Fin (24+24)) = 22 then u7 h else 0) + (if (28 : Fin (24+24)) = 31 then o7 h else 0) + (if (28 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 28 (Corr_row_8 h 28) (Corrp_row_8 h 28) (correction_products_8 h 28)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 28 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 4).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 28 = -(extra h 8 4).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_29 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 29 = (if (29 : Fin (24+24)) = 8 then d7 h else 0) + (if (29 : Fin (24+24)) = 22 then u7 h else 0) + (if (29 : Fin (24+24)) = 31 then o7 h else 0) + (if (29 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 29 (Corr_row_8 h 29) (Corrp_row_8 h 29) (correction_products_8 h 29)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 29 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 5).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 29 = -(extra h 8 5).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_30 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 30 = (if (30 : Fin (24+24)) = 8 then d7 h else 0) + (if (30 : Fin (24+24)) = 22 then u7 h else 0) + (if (30 : Fin (24+24)) = 31 then o7 h else 0) + (if (30 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 30 (Corr_row_8 h 30) (Corrp_row_8 h 30) (correction_products_8 h 30)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 30 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 6).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 30 = -(extra h 8 6).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_31 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 31 = (if (31 : Fin (24+24)) = 8 then d7 h else 0) + (if (31 : Fin (24+24)) = 22 then u7 h else 0) + (if (31 : Fin (24+24)) = 31 then o7 h else 0) + (if (31 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 31 (Corr_row_8 h 31) (Corrp_row_8 h 31) (correction_products_8 h 31)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 31 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 7).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 31 = -(extra h 8 7).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_32 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 32 = (if (32 : Fin (24+24)) = 8 then d7 h else 0) + (if (32 : Fin (24+24)) = 22 then u7 h else 0) + (if (32 : Fin (24+24)) = 31 then o7 h else 0) + (if (32 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 32 (Corr_row_8 h 32) (Corrp_row_8 h 32) (correction_products_8 h 32)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 32 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 8).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 32 = -(extra h 8 8).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring
  all_goals
    rw [cast_pq h]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    <;> ring

theorem H_value_8_33 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 33 = (if (33 : Fin (24+24)) = 8 then d7 h else 0) + (if (33 : Fin (24+24)) = 22 then u7 h else 0) + (if (33 : Fin (24+24)) = 31 then o7 h else 0) + (if (33 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 33 (Corr_row_8 h 33) (Corrp_row_8 h 33) (correction_products_8 h 33)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 33 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 9).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 33 = -(extra h 8 9).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_34 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 34 = (if (34 : Fin (24+24)) = 8 then d7 h else 0) + (if (34 : Fin (24+24)) = 22 then u7 h else 0) + (if (34 : Fin (24+24)) = 31 then o7 h else 0) + (if (34 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 34 (Corr_row_8 h 34) (Corrp_row_8 h 34) (correction_products_8 h 34)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 34 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 10).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 34 = -(extra h 8 10).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_35 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 35 = (if (35 : Fin (24+24)) = 8 then d7 h else 0) + (if (35 : Fin (24+24)) = 22 then u7 h else 0) + (if (35 : Fin (24+24)) = 31 then o7 h else 0) + (if (35 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 35 (Corr_row_8 h 35) (Corrp_row_8 h 35) (correction_products_8 h 35)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 35 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 11).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 35 = -(extra h 8 11).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_36 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 36 = (if (36 : Fin (24+24)) = 8 then d7 h else 0) + (if (36 : Fin (24+24)) = 22 then u7 h else 0) + (if (36 : Fin (24+24)) = 31 then o7 h else 0) + (if (36 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 36 (Corr_row_8 h 36) (Corrp_row_8 h 36) (correction_products_8 h 36)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 36 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 12).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 36 = -(extra h 8 12).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_37 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 37 = (if (37 : Fin (24+24)) = 8 then d7 h else 0) + (if (37 : Fin (24+24)) = 22 then u7 h else 0) + (if (37 : Fin (24+24)) = 31 then o7 h else 0) + (if (37 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 37 (Corr_row_8 h 37) (Corrp_row_8 h 37) (correction_products_8 h 37)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 37 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 13).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 37 = -(extra h 8 13).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_38 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 38 = (if (38 : Fin (24+24)) = 8 then d7 h else 0) + (if (38 : Fin (24+24)) = 22 then u7 h else 0) + (if (38 : Fin (24+24)) = 31 then o7 h else 0) + (if (38 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 38 (Corr_row_8 h 38) (Corrp_row_8 h 38) (correction_products_8 h 38)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 38 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 14).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 38 = -(extra h 8 14).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_39 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 39 = (if (39 : Fin (24+24)) = 8 then d7 h else 0) + (if (39 : Fin (24+24)) = 22 then u7 h else 0) + (if (39 : Fin (24+24)) = 31 then o7 h else 0) + (if (39 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 39 (Corr_row_8 h 39) (Corrp_row_8 h 39) (correction_products_8 h 39)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 39 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 15).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 39 = -(extra h 8 15).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_40 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 40 = (if (40 : Fin (24+24)) = 8 then d7 h else 0) + (if (40 : Fin (24+24)) = 22 then u7 h else 0) + (if (40 : Fin (24+24)) = 31 then o7 h else 0) + (if (40 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 40 (Corr_row_8 h 40) (Corrp_row_8 h 40) (correction_products_8 h 40)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 40 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 16).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 40 = -(extra h 8 16).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_41 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 41 = (if (41 : Fin (24+24)) = 8 then d7 h else 0) + (if (41 : Fin (24+24)) = 22 then u7 h else 0) + (if (41 : Fin (24+24)) = 31 then o7 h else 0) + (if (41 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 41 (Corr_row_8 h 41) (Corrp_row_8 h 41) (correction_products_8 h 41)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 41 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 17).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 41 = -(extra h 8 17).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_42 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 42 = (if (42 : Fin (24+24)) = 8 then d7 h else 0) + (if (42 : Fin (24+24)) = 22 then u7 h else 0) + (if (42 : Fin (24+24)) = 31 then o7 h else 0) + (if (42 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 42 (Corr_row_8 h 42) (Corrp_row_8 h 42) (correction_products_8 h 42)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 42 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 18).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 42 = -(extra h 8 18).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_43 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 43 = (if (43 : Fin (24+24)) = 8 then d7 h else 0) + (if (43 : Fin (24+24)) = 22 then u7 h else 0) + (if (43 : Fin (24+24)) = 31 then o7 h else 0) + (if (43 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 43 (Corr_row_8 h 43) (Corrp_row_8 h 43) (correction_products_8 h 43)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 43 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 19).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 43 = -(extra h 8 19).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_44 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 44 = (if (44 : Fin (24+24)) = 8 then d7 h else 0) + (if (44 : Fin (24+24)) = 22 then u7 h else 0) + (if (44 : Fin (24+24)) = 31 then o7 h else 0) + (if (44 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 44 (Corr_row_8 h 44) (Corrp_row_8 h 44) (correction_products_8 h 44)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 44 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 20).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 44 = -(extra h 8 20).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_45 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 45 = (if (45 : Fin (24+24)) = 8 then d7 h else 0) + (if (45 : Fin (24+24)) = 22 then u7 h else 0) + (if (45 : Fin (24+24)) = 31 then o7 h else 0) + (if (45 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 45 (Corr_row_8 h 45) (Corrp_row_8 h 45) (correction_products_8 h 45)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 45 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 21).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 45 = -(extra h 8 21).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_46 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 46 = (if (46 : Fin (24+24)) = 8 then d7 h else 0) + (if (46 : Fin (24+24)) = 22 then u7 h else 0) + (if (46 : Fin (24+24)) = 31 then o7 h else 0) + (if (46 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 46 (Corr_row_8 h 46) (Corrp_row_8 h 46) (correction_products_8 h 46)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 46 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 22).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 46 = -(extra h 8 22).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_8_47 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 8 47 = (if (47 : Fin (24+24)) = 8 then d7 h else 0) + (if (47 : Fin (24+24)) = 22 then u7 h else 0) + (if (47 : Fin (24+24)) = 31 then o7 h else 0) + (if (47 : Fin (24+24)) = 47 then 3 * α else 0) := by
  rw [H_entry h hh0 hh1 8 47 (Corr_row_8 h 47) (Corrp_row_8 h 47) (correction_products_8 h 47)]
  rw [mode_square_row_8, lambda_row_8]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 8 47 = 0 := by
    change (-(CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 23).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 8 47 = -(extra h 8 23).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_row_8 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (j : Fin (24+24)) : H h 8 j = (if j = 8 then d7 h else 0) + (if j = 22 then u7 h else 0) + (if j = 31 then o7 h else 0) + (if j = 47 then 3 * α else 0) := by
  fin_cases j
  · exact H_value_8_0 h hh0 hh1
  · exact H_value_8_1 h hh0 hh1
  · exact H_value_8_2 h hh0 hh1
  · exact H_value_8_3 h hh0 hh1
  · exact H_value_8_4 h hh0 hh1
  · exact H_value_8_5 h hh0 hh1
  · exact H_value_8_6 h hh0 hh1
  · exact H_value_8_7 h hh0 hh1
  · exact H_value_8_8 h hh0 hh1
  · exact H_value_8_9 h hh0 hh1
  · exact H_value_8_10 h hh0 hh1
  · exact H_value_8_11 h hh0 hh1
  · exact H_value_8_12 h hh0 hh1
  · exact H_value_8_13 h hh0 hh1
  · exact H_value_8_14 h hh0 hh1
  · exact H_value_8_15 h hh0 hh1
  · exact H_value_8_16 h hh0 hh1
  · exact H_value_8_17 h hh0 hh1
  · exact H_value_8_18 h hh0 hh1
  · exact H_value_8_19 h hh0 hh1
  · exact H_value_8_20 h hh0 hh1
  · exact H_value_8_21 h hh0 hh1
  · exact H_value_8_22 h hh0 hh1
  · exact H_value_8_23 h hh0 hh1
  · exact H_value_8_24 h hh0 hh1
  · exact H_value_8_25 h hh0 hh1
  · exact H_value_8_26 h hh0 hh1
  · exact H_value_8_27 h hh0 hh1
  · exact H_value_8_28 h hh0 hh1
  · exact H_value_8_29 h hh0 hh1
  · exact H_value_8_30 h hh0 hh1
  · exact H_value_8_31 h hh0 hh1
  · exact H_value_8_32 h hh0 hh1
  · exact H_value_8_33 h hh0 hh1
  · exact H_value_8_34 h hh0 hh1
  · exact H_value_8_35 h hh0 hh1
  · exact H_value_8_36 h hh0 hh1
  · exact H_value_8_37 h hh0 hh1
  · exact H_value_8_38 h hh0 hh1
  · exact H_value_8_39 h hh0 hh1
  · exact H_value_8_40 h hh0 hh1
  · exact H_value_8_41 h hh0 hh1
  · exact H_value_8_42 h hh0 hh1
  · exact H_value_8_43 h hh0 hh1
  · exact H_value_8_44 h hh0 hh1
  · exact H_value_8_45 h hh0 hh1
  · exact H_value_8_46 h hh0 hh1
  · exact H_value_8_47 h hh0 hh1

theorem H_value_32_0 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 0 = (if (0 : Fin (24+24)) = 32 then d7 h else 0) + (if (0 : Fin (24+24)) = 7 then u7 h else 0) + (if (0 : Fin (24+24)) = 23 then -3 * α else 0) + (if (0 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 0 (Corr_row_32 h 0) (Corrp_row_32 h 0) (correction_products_32 h 0)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 0 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 0).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 0 = (extra h 8 0).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_1 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 1 = (if (1 : Fin (24+24)) = 32 then d7 h else 0) + (if (1 : Fin (24+24)) = 7 then u7 h else 0) + (if (1 : Fin (24+24)) = 23 then -3 * α else 0) + (if (1 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 1 (Corr_row_32 h 1) (Corrp_row_32 h 1) (correction_products_32 h 1)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 1 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 1).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 1 = (extra h 8 1).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_2 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 2 = (if (2 : Fin (24+24)) = 32 then d7 h else 0) + (if (2 : Fin (24+24)) = 7 then u7 h else 0) + (if (2 : Fin (24+24)) = 23 then -3 * α else 0) + (if (2 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 2 (Corr_row_32 h 2) (Corrp_row_32 h 2) (correction_products_32 h 2)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 2 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 2).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 2 = (extra h 8 2).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_3 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 3 = (if (3 : Fin (24+24)) = 32 then d7 h else 0) + (if (3 : Fin (24+24)) = 7 then u7 h else 0) + (if (3 : Fin (24+24)) = 23 then -3 * α else 0) + (if (3 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 3 (Corr_row_32 h 3) (Corrp_row_32 h 3) (correction_products_32 h 3)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 3 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 3).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 3 = (extra h 8 3).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_4 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 4 = (if (4 : Fin (24+24)) = 32 then d7 h else 0) + (if (4 : Fin (24+24)) = 7 then u7 h else 0) + (if (4 : Fin (24+24)) = 23 then -3 * α else 0) + (if (4 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 4 (Corr_row_32 h 4) (Corrp_row_32 h 4) (correction_products_32 h 4)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 4 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 4).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 4 = (extra h 8 4).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_5 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 5 = (if (5 : Fin (24+24)) = 32 then d7 h else 0) + (if (5 : Fin (24+24)) = 7 then u7 h else 0) + (if (5 : Fin (24+24)) = 23 then -3 * α else 0) + (if (5 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 5 (Corr_row_32 h 5) (Corrp_row_32 h 5) (correction_products_32 h 5)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 5 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 5).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 5 = (extra h 8 5).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_6 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 6 = (if (6 : Fin (24+24)) = 32 then d7 h else 0) + (if (6 : Fin (24+24)) = 7 then u7 h else 0) + (if (6 : Fin (24+24)) = 23 then -3 * α else 0) + (if (6 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 6 (Corr_row_32 h 6) (Corrp_row_32 h 6) (correction_products_32 h 6)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 6 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 6).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 6 = (extra h 8 6).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_7 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 7 = (if (7 : Fin (24+24)) = 32 then d7 h else 0) + (if (7 : Fin (24+24)) = 7 then u7 h else 0) + (if (7 : Fin (24+24)) = 23 then -3 * α else 0) + (if (7 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 7 (Corr_row_32 h 7) (Corrp_row_32 h 7) (correction_products_32 h 7)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 7 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 7).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 7 = (extra h 8 7).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_8 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 8 = (if (8 : Fin (24+24)) = 32 then d7 h else 0) + (if (8 : Fin (24+24)) = 7 then u7 h else 0) + (if (8 : Fin (24+24)) = 23 then -3 * α else 0) + (if (8 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 8 (Corr_row_32 h 8) (Corrp_row_32 h 8) (correction_products_32 h 8)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 8 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 8).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 8 = (extra h 8 8).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring
  all_goals
    rw [cast_pq h]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    <;> ring

theorem H_value_32_9 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 9 = (if (9 : Fin (24+24)) = 32 then d7 h else 0) + (if (9 : Fin (24+24)) = 7 then u7 h else 0) + (if (9 : Fin (24+24)) = 23 then -3 * α else 0) + (if (9 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 9 (Corr_row_32 h 9) (Corrp_row_32 h 9) (correction_products_32 h 9)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 9 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 9).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 9 = (extra h 8 9).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_10 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 10 = (if (10 : Fin (24+24)) = 32 then d7 h else 0) + (if (10 : Fin (24+24)) = 7 then u7 h else 0) + (if (10 : Fin (24+24)) = 23 then -3 * α else 0) + (if (10 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 10 (Corr_row_32 h 10) (Corrp_row_32 h 10) (correction_products_32 h 10)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 10 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 10).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 10 = (extra h 8 10).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_11 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 11 = (if (11 : Fin (24+24)) = 32 then d7 h else 0) + (if (11 : Fin (24+24)) = 7 then u7 h else 0) + (if (11 : Fin (24+24)) = 23 then -3 * α else 0) + (if (11 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 11 (Corr_row_32 h 11) (Corrp_row_32 h 11) (correction_products_32 h 11)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 11 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 11).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 11 = (extra h 8 11).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_12 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 12 = (if (12 : Fin (24+24)) = 32 then d7 h else 0) + (if (12 : Fin (24+24)) = 7 then u7 h else 0) + (if (12 : Fin (24+24)) = 23 then -3 * α else 0) + (if (12 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 12 (Corr_row_32 h 12) (Corrp_row_32 h 12) (correction_products_32 h 12)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 12 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 12).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 12 = (extra h 8 12).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_13 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 13 = (if (13 : Fin (24+24)) = 32 then d7 h else 0) + (if (13 : Fin (24+24)) = 7 then u7 h else 0) + (if (13 : Fin (24+24)) = 23 then -3 * α else 0) + (if (13 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 13 (Corr_row_32 h 13) (Corrp_row_32 h 13) (correction_products_32 h 13)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 13 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 13).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 13 = (extra h 8 13).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_14 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 14 = (if (14 : Fin (24+24)) = 32 then d7 h else 0) + (if (14 : Fin (24+24)) = 7 then u7 h else 0) + (if (14 : Fin (24+24)) = 23 then -3 * α else 0) + (if (14 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 14 (Corr_row_32 h 14) (Corrp_row_32 h 14) (correction_products_32 h 14)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 14 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 14).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 14 = (extra h 8 14).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_15 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 15 = (if (15 : Fin (24+24)) = 32 then d7 h else 0) + (if (15 : Fin (24+24)) = 7 then u7 h else 0) + (if (15 : Fin (24+24)) = 23 then -3 * α else 0) + (if (15 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 15 (Corr_row_32 h 15) (Corrp_row_32 h 15) (correction_products_32 h 15)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 15 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 15).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 15 = (extra h 8 15).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_16 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 16 = (if (16 : Fin (24+24)) = 32 then d7 h else 0) + (if (16 : Fin (24+24)) = 7 then u7 h else 0) + (if (16 : Fin (24+24)) = 23 then -3 * α else 0) + (if (16 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 16 (Corr_row_32 h 16) (Corrp_row_32 h 16) (correction_products_32 h 16)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 16 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 16).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 16 = (extra h 8 16).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_17 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 17 = (if (17 : Fin (24+24)) = 32 then d7 h else 0) + (if (17 : Fin (24+24)) = 7 then u7 h else 0) + (if (17 : Fin (24+24)) = 23 then -3 * α else 0) + (if (17 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 17 (Corr_row_32 h 17) (Corrp_row_32 h 17) (correction_products_32 h 17)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 17 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 17).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 17 = (extra h 8 17).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_18 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 18 = (if (18 : Fin (24+24)) = 32 then d7 h else 0) + (if (18 : Fin (24+24)) = 7 then u7 h else 0) + (if (18 : Fin (24+24)) = 23 then -3 * α else 0) + (if (18 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 18 (Corr_row_32 h 18) (Corrp_row_32 h 18) (correction_products_32 h 18)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 18 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 18).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 18 = (extra h 8 18).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_19 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 19 = (if (19 : Fin (24+24)) = 32 then d7 h else 0) + (if (19 : Fin (24+24)) = 7 then u7 h else 0) + (if (19 : Fin (24+24)) = 23 then -3 * α else 0) + (if (19 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 19 (Corr_row_32 h 19) (Corrp_row_32 h 19) (correction_products_32 h 19)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 19 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 19).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 19 = (extra h 8 19).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_20 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 20 = (if (20 : Fin (24+24)) = 32 then d7 h else 0) + (if (20 : Fin (24+24)) = 7 then u7 h else 0) + (if (20 : Fin (24+24)) = 23 then -3 * α else 0) + (if (20 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 20 (Corr_row_32 h 20) (Corrp_row_32 h 20) (correction_products_32 h 20)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 20 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 20).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 20 = (extra h 8 20).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_21 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 21 = (if (21 : Fin (24+24)) = 32 then d7 h else 0) + (if (21 : Fin (24+24)) = 7 then u7 h else 0) + (if (21 : Fin (24+24)) = 23 then -3 * α else 0) + (if (21 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 21 (Corr_row_32 h 21) (Corrp_row_32 h 21) (correction_products_32 h 21)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 21 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 21).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 21 = (extra h 8 21).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_22 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 22 = (if (22 : Fin (24+24)) = 32 then d7 h else 0) + (if (22 : Fin (24+24)) = 7 then u7 h else 0) + (if (22 : Fin (24+24)) = 23 then -3 * α else 0) + (if (22 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 22 (Corr_row_32 h 22) (Corrp_row_32 h 22) (correction_products_32 h 22)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 22 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 22).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 22 = (extra h 8 22).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_23 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 23 = (if (23 : Fin (24+24)) = 32 then d7 h else 0) + (if (23 : Fin (24+24)) = 7 then u7 h else 0) + (if (23 : Fin (24+24)) = 23 then -3 * α else 0) + (if (23 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 23 (Corr_row_32 h 23) (Corrp_row_32 h 23) (correction_products_32 h 23)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 23 = 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 23).im) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 23 = (extra h 8 23).im := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_24 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 24 = (if (24 : Fin (24+24)) = 32 then d7 h else 0) + (if (24 : Fin (24+24)) = 7 then u7 h else 0) + (if (24 : Fin (24+24)) = 23 then -3 * α else 0) + (if (24 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 24 (Corr_row_32 h 24) (Corrp_row_32 h 24) (correction_products_32 h 24)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 24 = ZPN209.litN h (s h) 8 0 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 0).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 24 = (extra h 8 0).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_25 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 25 = (if (25 : Fin (24+24)) = 32 then d7 h else 0) + (if (25 : Fin (24+24)) = 7 then u7 h else 0) + (if (25 : Fin (24+24)) = 23 then -3 * α else 0) + (if (25 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 25 (Corr_row_32 h 25) (Corrp_row_32 h 25) (correction_products_32 h 25)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 25 = ZPN209.litN h (s h) 8 1 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 1).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 25 = (extra h 8 1).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_26 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 26 = (if (26 : Fin (24+24)) = 32 then d7 h else 0) + (if (26 : Fin (24+24)) = 7 then u7 h else 0) + (if (26 : Fin (24+24)) = 23 then -3 * α else 0) + (if (26 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 26 (Corr_row_32 h 26) (Corrp_row_32 h 26) (correction_products_32 h 26)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 26 = ZPN209.litN h (s h) 8 2 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 2).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 26 = (extra h 8 2).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_27 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 27 = (if (27 : Fin (24+24)) = 32 then d7 h else 0) + (if (27 : Fin (24+24)) = 7 then u7 h else 0) + (if (27 : Fin (24+24)) = 23 then -3 * α else 0) + (if (27 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 27 (Corr_row_32 h 27) (Corrp_row_32 h 27) (correction_products_32 h 27)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 27 = ZPN209.litN h (s h) 8 3 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 3).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 27 = (extra h 8 3).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_28 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 28 = (if (28 : Fin (24+24)) = 32 then d7 h else 0) + (if (28 : Fin (24+24)) = 7 then u7 h else 0) + (if (28 : Fin (24+24)) = 23 then -3 * α else 0) + (if (28 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 28 (Corr_row_32 h 28) (Corrp_row_32 h 28) (correction_products_32 h 28)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 28 = ZPN209.litN h (s h) 8 4 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 4).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 28 = (extra h 8 4).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_29 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 29 = (if (29 : Fin (24+24)) = 32 then d7 h else 0) + (if (29 : Fin (24+24)) = 7 then u7 h else 0) + (if (29 : Fin (24+24)) = 23 then -3 * α else 0) + (if (29 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 29 (Corr_row_32 h 29) (Corrp_row_32 h 29) (correction_products_32 h 29)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 29 = ZPN209.litN h (s h) 8 5 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 5).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 29 = (extra h 8 5).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_30 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 30 = (if (30 : Fin (24+24)) = 32 then d7 h else 0) + (if (30 : Fin (24+24)) = 7 then u7 h else 0) + (if (30 : Fin (24+24)) = 23 then -3 * α else 0) + (if (30 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 30 (Corr_row_32 h 30) (Corrp_row_32 h 30) (correction_products_32 h 30)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 30 = ZPN209.litN h (s h) 8 6 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 6).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 30 = (extra h 8 6).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_31 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 31 = (if (31 : Fin (24+24)) = 32 then d7 h else 0) + (if (31 : Fin (24+24)) = 7 then u7 h else 0) + (if (31 : Fin (24+24)) = 23 then -3 * α else 0) + (if (31 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 31 (Corr_row_32 h 31) (Corrp_row_32 h 31) (correction_products_32 h 31)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 31 = ZPN209.litN h (s h) 8 7 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 7).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 31 = (extra h 8 7).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_32 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 32 = (if (32 : Fin (24+24)) = 32 then d7 h else 0) + (if (32 : Fin (24+24)) = 7 then u7 h else 0) + (if (32 : Fin (24+24)) = 23 then -3 * α else 0) + (if (32 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 32 (Corr_row_32 h 32) (Corrp_row_32 h 32) (correction_products_32 h 32)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 32 = ZPN209.litN h (s h) 8 8 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 8).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 32 = (extra h 8 8).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring
  all_goals
    rw [cast_pq h]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    <;> ring

theorem H_value_32_33 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 33 = (if (33 : Fin (24+24)) = 32 then d7 h else 0) + (if (33 : Fin (24+24)) = 7 then u7 h else 0) + (if (33 : Fin (24+24)) = 23 then -3 * α else 0) + (if (33 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 33 (Corr_row_32 h 33) (Corrp_row_32 h 33) (correction_products_32 h 33)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 33 = ZPN209.litN h (s h) 8 9 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 9).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 33 = (extra h 8 9).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_34 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 34 = (if (34 : Fin (24+24)) = 32 then d7 h else 0) + (if (34 : Fin (24+24)) = 7 then u7 h else 0) + (if (34 : Fin (24+24)) = 23 then -3 * α else 0) + (if (34 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 34 (Corr_row_32 h 34) (Corrp_row_32 h 34) (correction_products_32 h 34)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 34 = ZPN209.litN h (s h) 8 10 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 10).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 34 = (extra h 8 10).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_35 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 35 = (if (35 : Fin (24+24)) = 32 then d7 h else 0) + (if (35 : Fin (24+24)) = 7 then u7 h else 0) + (if (35 : Fin (24+24)) = 23 then -3 * α else 0) + (if (35 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 35 (Corr_row_32 h 35) (Corrp_row_32 h 35) (correction_products_32 h 35)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 35 = ZPN209.litN h (s h) 8 11 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 11).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 35 = (extra h 8 11).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_36 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 36 = (if (36 : Fin (24+24)) = 32 then d7 h else 0) + (if (36 : Fin (24+24)) = 7 then u7 h else 0) + (if (36 : Fin (24+24)) = 23 then -3 * α else 0) + (if (36 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 36 (Corr_row_32 h 36) (Corrp_row_32 h 36) (correction_products_32 h 36)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 36 = ZPN209.litN h (s h) 8 12 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 12).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 36 = (extra h 8 12).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_37 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 37 = (if (37 : Fin (24+24)) = 32 then d7 h else 0) + (if (37 : Fin (24+24)) = 7 then u7 h else 0) + (if (37 : Fin (24+24)) = 23 then -3 * α else 0) + (if (37 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 37 (Corr_row_32 h 37) (Corrp_row_32 h 37) (correction_products_32 h 37)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 37 = ZPN209.litN h (s h) 8 13 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 13).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 37 = (extra h 8 13).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_38 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 38 = (if (38 : Fin (24+24)) = 32 then d7 h else 0) + (if (38 : Fin (24+24)) = 7 then u7 h else 0) + (if (38 : Fin (24+24)) = 23 then -3 * α else 0) + (if (38 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 38 (Corr_row_32 h 38) (Corrp_row_32 h 38) (correction_products_32 h 38)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 38 = ZPN209.litN h (s h) 8 14 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 14).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 38 = (extra h 8 14).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_39 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 39 = (if (39 : Fin (24+24)) = 32 then d7 h else 0) + (if (39 : Fin (24+24)) = 7 then u7 h else 0) + (if (39 : Fin (24+24)) = 23 then -3 * α else 0) + (if (39 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 39 (Corr_row_32 h 39) (Corrp_row_32 h 39) (correction_products_32 h 39)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 39 = ZPN209.litN h (s h) 8 15 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 15).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 39 = (extra h 8 15).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_40 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 40 = (if (40 : Fin (24+24)) = 32 then d7 h else 0) + (if (40 : Fin (24+24)) = 7 then u7 h else 0) + (if (40 : Fin (24+24)) = 23 then -3 * α else 0) + (if (40 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 40 (Corr_row_32 h 40) (Corrp_row_32 h 40) (correction_products_32 h 40)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 40 = ZPN209.litN h (s h) 8 16 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 16).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 40 = (extra h 8 16).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_41 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 41 = (if (41 : Fin (24+24)) = 32 then d7 h else 0) + (if (41 : Fin (24+24)) = 7 then u7 h else 0) + (if (41 : Fin (24+24)) = 23 then -3 * α else 0) + (if (41 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 41 (Corr_row_32 h 41) (Corrp_row_32 h 41) (correction_products_32 h 41)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 41 = ZPN209.litN h (s h) 8 17 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 17).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 41 = (extra h 8 17).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_42 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 42 = (if (42 : Fin (24+24)) = 32 then d7 h else 0) + (if (42 : Fin (24+24)) = 7 then u7 h else 0) + (if (42 : Fin (24+24)) = 23 then -3 * α else 0) + (if (42 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 42 (Corr_row_32 h 42) (Corrp_row_32 h 42) (correction_products_32 h 42)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 42 = ZPN209.litN h (s h) 8 18 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 18).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 42 = (extra h 8 18).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_43 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 43 = (if (43 : Fin (24+24)) = 32 then d7 h else 0) + (if (43 : Fin (24+24)) = 7 then u7 h else 0) + (if (43 : Fin (24+24)) = 23 then -3 * α else 0) + (if (43 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 43 (Corr_row_32 h 43) (Corrp_row_32 h 43) (correction_products_32 h 43)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 43 = ZPN209.litN h (s h) 8 19 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 19).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 43 = (extra h 8 19).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_44 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 44 = (if (44 : Fin (24+24)) = 32 then d7 h else 0) + (if (44 : Fin (24+24)) = 7 then u7 h else 0) + (if (44 : Fin (24+24)) = 23 then -3 * α else 0) + (if (44 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 44 (Corr_row_32 h 44) (Corrp_row_32 h 44) (correction_products_32 h 44)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 44 = ZPN209.litN h (s h) 8 20 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 20).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 44 = (extra h 8 20).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_45 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 45 = (if (45 : Fin (24+24)) = 32 then d7 h else 0) + (if (45 : Fin (24+24)) = 7 then u7 h else 0) + (if (45 : Fin (24+24)) = 23 then -3 * α else 0) + (if (45 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 45 (Corr_row_32 h 45) (Corrp_row_32 h 45) (correction_products_32 h 45)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 45 = ZPN209.litN h (s h) 8 21 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 21).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 45 = (extra h 8 21).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_46 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 46 = (if (46 : Fin (24+24)) = 32 then d7 h else 0) + (if (46 : Fin (24+24)) = 7 then u7 h else 0) + (if (46 : Fin (24+24)) = 23 then -3 * α else 0) + (if (46 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 46 (Corr_row_32 h 46) (Corrp_row_32 h 46) (correction_products_32 h 46)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 46 = ZPN209.litN h (s h) 8 22 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 22).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 46 = (extra h 8 22).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_value_32_47 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : H h 32 47 = (if (47 : Fin (24+24)) = 32 then d7 h else 0) + (if (47 : Fin (24+24)) = 7 then u7 h else 0) + (if (47 : Fin (24+24)) = 23 then -3 * α else 0) + (if (47 : Fin (24+24)) = 46 then u7 h else 0) := by
  rw [H_entry h hh0 hh1 32 47 (Corr_row_32 h 47) (Corrp_row_32 h 47) (correction_products_32 h 47)]
  rw [mode_square_row_32, lambda_row_32]

  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h))) 32 47 = ZPN209.litN h (s h) 8 23 := by
    change ((CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) 8 23).re) = _
    simp [CPhysOutputHermitianSymmetries134.lift]
  have he : rho (extra h) 32 47 = (extra h 8 23).re := rfl
  rw [hn, he, extra_entry]
  norm_num [N_row_8, GL_entry_8, LL_entry_8, L_row_8, d6, d7, o7, u7, Matrix.one_apply, Fin.ext_iff, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  <;> push_cast [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
  <;> (try simp only [Complex.ofReal_re, Complex.ofReal_im])
  <;> ring

theorem H_row_32 (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (j : Fin (24+24)) : H h 32 j = (if j = 32 then d7 h else 0) + (if j = 7 then u7 h else 0) + (if j = 23 then -3 * α else 0) + (if j = 46 then u7 h else 0) := by
  fin_cases j
  · exact H_value_32_0 h hh0 hh1
  · exact H_value_32_1 h hh0 hh1
  · exact H_value_32_2 h hh0 hh1
  · exact H_value_32_3 h hh0 hh1
  · exact H_value_32_4 h hh0 hh1
  · exact H_value_32_5 h hh0 hh1
  · exact H_value_32_6 h hh0 hh1
  · exact H_value_32_7 h hh0 hh1
  · exact H_value_32_8 h hh0 hh1
  · exact H_value_32_9 h hh0 hh1
  · exact H_value_32_10 h hh0 hh1
  · exact H_value_32_11 h hh0 hh1
  · exact H_value_32_12 h hh0 hh1
  · exact H_value_32_13 h hh0 hh1
  · exact H_value_32_14 h hh0 hh1
  · exact H_value_32_15 h hh0 hh1
  · exact H_value_32_16 h hh0 hh1
  · exact H_value_32_17 h hh0 hh1
  · exact H_value_32_18 h hh0 hh1
  · exact H_value_32_19 h hh0 hh1
  · exact H_value_32_20 h hh0 hh1
  · exact H_value_32_21 h hh0 hh1
  · exact H_value_32_22 h hh0 hh1
  · exact H_value_32_23 h hh0 hh1
  · exact H_value_32_24 h hh0 hh1
  · exact H_value_32_25 h hh0 hh1
  · exact H_value_32_26 h hh0 hh1
  · exact H_value_32_27 h hh0 hh1
  · exact H_value_32_28 h hh0 hh1
  · exact H_value_32_29 h hh0 hh1
  · exact H_value_32_30 h hh0 hh1
  · exact H_value_32_31 h hh0 hh1
  · exact H_value_32_32 h hh0 hh1
  · exact H_value_32_33 h hh0 hh1
  · exact H_value_32_34 h hh0 hh1
  · exact H_value_32_35 h hh0 hh1
  · exact H_value_32_36 h hh0 hh1
  · exact H_value_32_37 h hh0 hh1
  · exact H_value_32_38 h hh0 hh1
  · exact H_value_32_39 h hh0 hh1
  · exact H_value_32_40 h hh0 hh1
  · exact H_value_32_41 h hh0 hh1
  · exact H_value_32_42 h hh0 hh1
  · exact H_value_32_43 h hh0 hh1
  · exact H_value_32_44 h hh0 hh1
  · exact H_value_32_45 h hh0 hh1
  · exact H_value_32_46 h hh0 hh1
  · exact H_value_32_47 h hh0 hh1

end CPhysUnit557Row08Completion280
