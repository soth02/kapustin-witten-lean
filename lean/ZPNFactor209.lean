import ZPNRows7209
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
namespace ZPN209
noncomputable def cof (h r : ℝ) : Mat24 := fun u v =>
      match u.val, v.val with
      | 0, 0 => -2 * r ^ 4 - 2 * h ^ 2 * r ^ 2 + 2 * h ^ 4 * r ^ 2
      | 0, 7 => -r ^ 2 - 2 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 0, 14 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r + 3 * h ^ 5 * r
      | 0, 16 => h * r - (2 / 3 : ℝ) * h ^ 3 * r - 3 * h ^ 5 * r
      | 0, 23 => -r ^ 2 - 2 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 1, 1 => -2 * r ^ 4 + h ^ 2 - 2 * h ^ 2 * r ^ 2 -
          (14 / 3 : ℝ) * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (49 / 9 : ℝ) * h ^ 6
      | 1, 5 => r ^ 2 - 2 * h ^ 2 * r ^ 2 + h ^ 4 * r ^ 2
      | 1, 6 => r ^ 2 + 2 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 1, 15 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r + 3 * h ^ 5 * r
      | 1, 20 => h * r + (10 / 3 : ℝ) * h ^ 3 * r + h ^ 5 * r
      | 2, 2 => -2 * r ^ 4 + h ^ 2 - 2 * h ^ 2 * r ^ 2 -
          (14 / 3 : ℝ) * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (49 / 9 : ℝ) * h ^ 6
      | 2, 4 => -r ^ 2 + 2 * h ^ 2 * r ^ 2 - h ^ 4 * r ^ 2
      | 2, 12 => h * r - (2 / 3 : ℝ) * h ^ 3 * r - 3 * h ^ 5 * r
      | 2, 19 => -h * r - (10 / 3 : ℝ) * h ^ 3 * r - h ^ 5 * r
      | 2, 21 => r ^ 2 + 2 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | _, _ => 0
theorem factor_row_0 (h r : ℝ) (j : Fin 24) :
    dd h r 0 j = (r^2+h^2-1) * cof h r 0 j := by
  rw [dd_row_0]
  fin_cases j <;> norm_num [tab_dd, tab_dd_row0, cof] <;> ring
theorem factor_row_1 (h r : ℝ) (j : Fin 24) :
    dd h r 1 j = (r^2+h^2-1) * cof h r 1 j := by
  rw [dd_row_1]
  fin_cases j <;> norm_num [tab_dd, tab_dd_row1, cof] <;> ring
theorem factor_row_2 (h r : ℝ) (j : Fin 24) :
    dd h r 2 j = (r^2+h^2-1) * cof h r 2 j := by
  rw [dd_row_2]
  fin_cases j <;> norm_num [tab_dd, tab_dd_row2, cof] <;> ring
end ZPN209
