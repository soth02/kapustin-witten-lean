import ZPN7Delta214
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
open ZPN209
namespace ZPN7214
noncomputable def cof (h r : ℝ) : Mat24 := fun u v =>
      match u.val, v.val with
      | 21, 2 => r ^ 2 + 2 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 21, 4 => -r ^ 2 - 2 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 21, 11 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r - (7 / 3 : ℝ) * h ^ 5 * r
      | 21, 19 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r - (7 / 3 : ℝ) * h ^ 5 * r
      | 21, 21 => -2 * r ^ 4 + h ^ 2 - 2 * h ^ 2 * r ^ 2 + (2 / 3 : ℝ) * h ^ 4 + 2 * h ^ 4 * r ^ 2 + (1 / 9 : ℝ) * h ^ 6
      | 22, 3 => r ^ 2 + 2 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 22, 8 => -r ^ 2 + 2 * h ^ 2 + 2 * h ^ 2 * r ^ 2 - 4 * h ^ 4 - h ^ 4 * r ^ 2 - (14 / 9 : ℝ) * h ^ 6
      | 22, 17 => h * r + (10 / 3 : ℝ) * h ^ 3 * r + h ^ 5 * r
      | 22, 18 => h * r - (2 / 3 : ℝ) * h ^ 3 * r + (7 / 3 : ℝ) * h ^ 5 * r
      | 22, 22 => -2 * r ^ 4 + 2 * h ^ 2 - 2 * h ^ 2 * r ^ 2 - 4 * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (50 / 9 : ℝ) * h ^ 6
      | 23, 0 => -r ^ 2 - 2 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 23, 7 => r ^ 2 - 2 * h ^ 2 - 2 * h ^ 2 * r ^ 2 + 4 * h ^ 4 + h ^ 4 * r ^ 2 + (14 / 9 : ℝ) * h ^ 6
      | 23, 9 => h * r - (2 / 3 : ℝ) * h ^ 3 * r + (7 / 3 : ℝ) * h ^ 5 * r
      | 23, 16 => -h * r - (10 / 3 : ℝ) * h ^ 3 * r - h ^ 5 * r
      | 23, 23 => -2 * r ^ 4 + 2 * h ^ 2 - 2 * h ^ 2 * r ^ 2 - 4 * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (50 / 9 : ℝ) * h ^ 6
      | _, _ => 0
theorem factor_row_21 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 21 j = (r^2+h^2-1)*cof h r 21 j := by
  rw [ZPN7214.dd_row_21]
  fin_cases j <;> norm_num [ZPN7214.tab_dd_row21, cof, Fin.coe_ofNat_eq_mod] <;> ring
theorem factor_row_22 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 22 j = (r^2+h^2-1)*cof h r 22 j := by
  rw [ZPN7214.dd_row_22]
  fin_cases j <;> norm_num [ZPN7214.tab_dd_row22, cof, Fin.coe_ofNat_eq_mod] <;> ring
theorem factor_row_23 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 23 j = (r^2+h^2-1)*cof h r 23 j := by
  rw [ZPN7214.dd_row_23]
  fin_cases j <;> norm_num [ZPN7214.tab_dd_row23, cof, Fin.coe_ofNat_eq_mod] <;> ring
end ZPN7214
