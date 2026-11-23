import Physical
import Scalar
import CPhysUnit557Row26SupportSums652
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysUnit557Row26MatrixBindings652

theorem base_26_1 (z : Real) : IR307.base z 26 1 =
    -16 * (556 / 557 : ℝ) * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 18 +
      48 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) * (1 + z ^ 2) ^ 20 := by
  have h := IR307.base_ir z (1 : Fin 24)
  change IR307.base z 26 1 =
    (-16 * (556 / 557 : ℝ) * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 18 +
      48 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) * (1 + z ^ 2) ^ 20) *
      (if (1 : Fin 24) = 1 then (1 : ℝ) else 0) at h
  rw [h, if_pos rfl, mul_one]

theorem base_26_5 (z : Real) : IR307.base z 26 5 = 0 := by
  have h := IR307.base_ir z (5 : Fin 24)
  change IR307.base z 26 5 =
    (-16 * (556 / 557 : ℝ) * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 18 +
      48 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) * (1 + z ^ 2) ^ 20) *
      (if (5 : Fin 24) = 1 then (1 : ℝ) else 0) at h
  have hne : (5 : Fin 24) ≠ 1 := by decide
  rw [h, if_neg hne, mul_zero]

theorem base_26_10 (z : Real) : IR307.base z 26 10 = 0 := by
  have h := IR307.base_ir z (10 : Fin 24)
  change IR307.base z 26 10 =
    (-16 * (556 / 557 : ℝ) * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 18 +
      48 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) * (1 + z ^ 2) ^ 20) *
      (if (10 : Fin 24) = 1 then (1 : ℝ) else 0) at h
  have hne : (10 : Fin 24) ≠ 1 := by decide
  rw [h, if_neg hne, mul_zero]

theorem base_26_15 (z : Real) : IR307.base z 26 15 = 0 := by
  have h := IR307.base_ir z (15 : Fin 24)
  change IR307.base z 26 15 =
    (-16 * (556 / 557 : ℝ) * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 18 +
      48 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) * (1 + z ^ 2) ^ 20) *
      (if (15 : Fin 24) = 1 then (1 : ℝ) else 0) at h
  have hne : (15 : Fin 24) ≠ 1 := by decide
  rw [h, if_neg hne, mul_zero]

theorem base_26_20 (z : Real) : IR307.base z 26 20 = 0 := by
  have h := IR307.base_ir z (20 : Fin 24)
  change IR307.base z 26 20 =
    (-16 * (556 / 557 : ℝ) * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 18 +
      48 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) * (1 + z ^ 2) ^ 20) *
      (if (20 : Fin 24) = 1 then (1 : ℝ) else 0) at h
  have hne : (20 : Fin 24) ≠ 1 := by decide
  rw [h, if_neg hne, mul_zero]

theorem pc_scalar_1 (z : Real) : IR307.pc z 26 1 = IRScalar307.s1 z := by
  rw [IR307.pc_eq]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [base_26_1, IR307.product_la, IR307.product_al, IR307.product_a2]
  simp only [IR307.bind_a26_1, IR307.bind_a26_5, IR307.bind_a26_10, IR307.bind_a26_15, IR307.bind_a26_20, IR307.bind_a26_26, IR307.bind_a26_28, IR307.bind_a26_35, IR307.bind_a26_36, IR307.bind_a26_43, IR307.bind_a1_1, IR307.bind_a5_1, IR307.bind_a10_1, IR307.bind_a15_1, IR307.bind_a20_1, IR307.bind_a28_1, IR307.bind_a35_1, IR307.bind_a36_1, IR307.bind_a43_1, IR307.bind_b26_1, IR307.lm_26_1, IR307.lm_26_26, IR307.lm_1_1, IR307.lm_5_1, IR307.lm_10_1, IR307.lm_15_1, IR307.lm_20_1, IR307.lm_28_1, IR307.lm_35_1, IR307.lm_36_1, IR307.lm_43_1, IRScalar307.s1]
  ring

theorem pc_scalar_5 (z : Real) : IR307.pc z 26 5 = IRScalar307.s5 z := by
  rw [IR307.pc_eq]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [base_26_5, IR307.product_la, IR307.product_al, IR307.product_a2]
  simp only [IR307.bind_a26_1, IR307.bind_a26_5, IR307.bind_a26_10, IR307.bind_a26_15, IR307.bind_a26_20, IR307.bind_a26_26, IR307.bind_a26_28, IR307.bind_a26_35, IR307.bind_a26_36, IR307.bind_a26_43, IR307.bind_a1_5, IR307.bind_a5_5, IR307.bind_a10_5, IR307.bind_a15_5, IR307.bind_a20_5, IR307.bind_a28_5, IR307.bind_a35_5, IR307.bind_a36_5, IR307.bind_a43_5, IR307.bind_b26_5, IR307.lm_26_1, IR307.lm_26_26, IR307.lm_1_5, IR307.lm_5_5, IR307.lm_10_5, IR307.lm_15_5, IR307.lm_20_5, IR307.lm_26_5, IR307.lm_28_5, IR307.lm_35_5, IR307.lm_36_5, IR307.lm_43_5, IRScalar307.s5]
  ring

theorem pc_scalar_10 (z : Real) : IR307.pc z 26 10 = IRScalar307.s10 z := by
  rw [IR307.pc_eq]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [base_26_10, IR307.product_la, IR307.product_al, IR307.product_a2]
  simp only [IR307.bind_a26_1, IR307.bind_a26_5, IR307.bind_a26_10, IR307.bind_a26_15, IR307.bind_a26_20, IR307.bind_a26_26, IR307.bind_a26_28, IR307.bind_a26_35, IR307.bind_a26_36, IR307.bind_a26_43, IR307.bind_a1_10, IR307.bind_a5_10, IR307.bind_a10_10, IR307.bind_a15_10, IR307.bind_a20_10, IR307.bind_a28_10, IR307.bind_a35_10, IR307.bind_a36_10, IR307.bind_a43_10, IR307.bind_b26_10, IR307.lm_26_1, IR307.lm_26_26, IR307.lm_1_10, IR307.lm_5_10, IR307.lm_10_10, IR307.lm_15_10, IR307.lm_20_10, IR307.lm_26_10, IR307.lm_28_10, IR307.lm_35_10, IR307.lm_36_10, IR307.lm_43_10, IRScalar307.s10]
  ring

theorem pc_scalar_15 (z : Real) : IR307.pc z 26 15 = IRScalar307.s15 z := by
  rw [IR307.pc_eq]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [base_26_15, IR307.product_la, IR307.product_al, IR307.product_a2]
  simp only [IR307.bind_a26_1, IR307.bind_a26_5, IR307.bind_a26_10, IR307.bind_a26_15, IR307.bind_a26_20, IR307.bind_a26_26, IR307.bind_a26_28, IR307.bind_a26_35, IR307.bind_a26_36, IR307.bind_a26_43, IR307.bind_a1_15, IR307.bind_a5_15, IR307.bind_a10_15, IR307.bind_a15_15, IR307.bind_a20_15, IR307.bind_a28_15, IR307.bind_a35_15, IR307.bind_a36_15, IR307.bind_a43_15, IR307.bind_b26_15, IR307.lm_26_1, IR307.lm_26_26, IR307.lm_1_15, IR307.lm_5_15, IR307.lm_10_15, IR307.lm_15_15, IR307.lm_20_15, IR307.lm_26_15, IR307.lm_28_15, IR307.lm_35_15, IR307.lm_36_15, IR307.lm_43_15, IRScalar307.s15]
  ring

theorem pc_scalar_20 (z : Real) : IR307.pc z 26 20 = IRScalar307.s20 z := by
  rw [IR307.pc_eq]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [base_26_20, IR307.product_la, IR307.product_al, IR307.product_a2]
  simp only [IR307.bind_a26_1, IR307.bind_a26_5, IR307.bind_a26_10, IR307.bind_a26_15, IR307.bind_a26_20, IR307.bind_a26_26, IR307.bind_a26_28, IR307.bind_a26_35, IR307.bind_a26_36, IR307.bind_a26_43, IR307.bind_a1_20, IR307.bind_a5_20, IR307.bind_a10_20, IR307.bind_a15_20, IR307.bind_a20_20, IR307.bind_a28_20, IR307.bind_a35_20, IR307.bind_a36_20, IR307.bind_a43_20, IR307.bind_b26_20, IR307.lm_26_1, IR307.lm_26_26, IR307.lm_1_20, IR307.lm_5_20, IR307.lm_10_20, IR307.lm_15_20, IR307.lm_20_20, IR307.lm_26_20, IR307.lm_28_20, IR307.lm_35_20, IR307.lm_36_20, IR307.lm_43_20, IRScalar307.s20]
  ring

end CPhysUnit557Row26MatrixBindings652
