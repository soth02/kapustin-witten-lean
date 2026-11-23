import ZPN5Dd214
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
namespace ZPN5214
noncomputable def cof (h r : ℝ) : Mat24 := fun u v =>
      match u.val, v.val with
      | 15, 1 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r + 3 * h ^ 5 * r
      | 15, 5 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r + 3 * h ^ 5 * r
      | 15, 10 => -r ^ 2 - 2 * r ^ 4 - 4 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 15, 15 => -2 * r ^ 4 - 2 * h ^ 2 * r ^ 2 + 2 * h ^ 4 * r ^ 2
      | 15, 20 => r ^ 2 + 2 * r ^ 4 + 4 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 16, 0 => h * r - (2 / 3 : ℝ) * h ^ 3 * r - 3 * h ^ 5 * r
      | 16, 9 => r ^ 2 + 2 * r ^ 4 + 4 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 16, 14 => r ^ 2 + 2 * r ^ 4 - h ^ 4 * r ^ 2
      | 16, 16 => -2 * r ^ 4 + h ^ 2 - 2 * h ^ 2 * r ^ 2 - (14 / 3 : ℝ) * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (49 / 9 : ℝ) * h ^ 6
      | 16, 23 => -h * r - (10 / 3 : ℝ) * h ^ 3 * r - h ^ 5 * r
      | 17, 3 => h * r - (2 / 3 : ℝ) * h ^ 3 * r - 3 * h ^ 5 * r
      | 17, 13 => -r ^ 2 - 2 * r ^ 4 + h ^ 4 * r ^ 2
      | 17, 17 => -2 * r ^ 4 + h ^ 2 - 2 * h ^ 2 * r ^ 2 - (14 / 3 : ℝ) * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (49 / 9 : ℝ) * h ^ 6
      | 17, 18 => -r ^ 2 - 2 * r ^ 4 - 4 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 17, 22 => h * r + (10 / 3 : ℝ) * h ^ 3 * r + h ^ 5 * r
      | _, _ => 0
theorem factor_row_15 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 15 j = (r^2+h^2-1)*cof h r 15 j := by
  rw [dd_row_15]
  fin_cases j <;> norm_num [row_dd_15, cof] <;> ring
theorem factor_row_16 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 16 j = (r^2+h^2-1)*cof h r 16 j := by
  rw [dd_row_16]
  fin_cases j <;> norm_num [row_dd_16, cof] <;> ring
theorem factor_row_17 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 17 j = (r^2+h^2-1)*cof h r 17 j := by
  rw [dd_row_17]
  fin_cases j <;> norm_num [row_dd_17, cof] <;> ring
end ZPN5214
