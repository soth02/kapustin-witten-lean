import D14Normalize662
set_option autoImplicit false
open scoped Matrix BigOperators
namespace MW43Dense14Column00Correspondence662
open Dense14Structural657

theorem row14_column00 (z : Real) :
    Dense14Structural657.Q z 14 0 = Dense14Structural657.Pclear z 14 0 := by
  rw [scalar_sum]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, N_real, iGL_real, LL_real, mode_14, lambda_left, lambda_right,
    square, a_entry, b_entry, lam_14, Matrix.one_apply]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [normalize_H0, normalize_H1, normalize_H2, normalize_S0, normalize_S1, normalize_HB]
  simp only [if_false, if_true]
  dsimp only [T0, T1, T2, T3, T4]
  ring

end MW43Dense14Column00Correspondence662

