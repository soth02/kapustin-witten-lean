import ZPN4Rows214
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363 ZPN209
namespace ZPNRows12To14214
theorem factor_row_12 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 12 j = (r^2+h^2-1) * ZPNRows12To14214.cof h r 12 j := by
  rw [ZPNRows12To14214.dd_row_12]
  fin_cases j <;> norm_num [ZPNRows12To14214.tab_dd_row12, ZPNRows12To14214.cof, Fin.coe_ofNat_eq_mod] <;> ring
theorem factor_row_13 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 13 j = (r^2+h^2-1) * ZPNRows12To14214.cof h r 13 j := by
  rw [ZPNRows12To14214.dd_row_13]
  fin_cases j <;> norm_num [ZPNRows12To14214.tab_dd_row13, ZPNRows12To14214.cof, Fin.coe_ofNat_eq_mod] <;> ring
theorem factor_row_14 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 14 j = (r^2+h^2-1) * ZPNRows12To14214.cof h r 14 j := by
  rw [ZPNRows12To14214.dd_row_14]
  fin_cases j <;> norm_num [ZPNRows12To14214.tab_dd_row14, ZPNRows12To14214.cof, Fin.coe_ofNat_eq_mod] <;> ring
end ZPNRows12To14214
