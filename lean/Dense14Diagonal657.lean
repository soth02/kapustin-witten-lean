import Dense14DiagonalProducts657
import Dense14DiagonalTable657
import Dense14PhysicalRows657
set_option autoImplicit false
open scoped Matrix BigOperators
namespace Dense14Structural657

set_option maxHeartbeats 800000 in
theorem entry_14_14 (z : ℝ) : Q z 14 14 = Pclear z 14 14 := by
  rw [q_14_14]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, N_real, iGL_real, LL_real, mode_14, la_diag14, al_diag14, aa_diag14, bb_diag14, a_row14, lam_14, Matrix.one_apply]
  norm_num only [α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [p14_0, v14_0, p14_9, v14_9, p14_14, v14_14, p14_16, v14_16, p14_27, v14_27, p14_37, v14_37, p14_41, v14_41, p14_42, v14_42, bp14, Fin.sum_univ_eight, Matrix.cons_val, B557.pev]
  norm_num [Fin.coe_ofNat_eq_mod]
  dsimp only [e, d, b, k]
  ring

end Dense14Structural657
