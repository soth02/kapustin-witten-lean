import ZPN3Stage2214
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
open ZPN209
namespace ZPN3Rows214
theorem factor_row_9 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 9 j = (r^2+h^2-1)*cof h r 9 j := by
  rw [dd_row_9]
  fin_cases j <;> norm_num [tab_dd_row9, cof] <;> ring
theorem factor_row_10 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 10 j = (r^2+h^2-1)*cof h r 10 j := by
  rw [dd_row_10]
  fin_cases j <;> norm_num [tab_dd_row10, cof] <;> ring
theorem factor_row_11 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 11 j = (r^2+h^2-1)*cof h r 11 j := by
  rw [dd_row_11]
  fin_cases j <;> norm_num [tab_dd_row11, cof] <;> ring
end ZPN3Rows214
