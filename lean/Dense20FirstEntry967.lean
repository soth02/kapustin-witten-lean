import Dense20ScalarRows967
import Dense20Coeff967
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace Dense20First967
open Dense20967 Dense20Coeff967
open Dense20Constants967 CPhysUnit557Rows20_21Clearing272
theorem entry20_20 (z : ℝ) : Q z 20 20 = Pclear z 20 20 := by
  rw [q20_20]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr20_20, ms20_20, il20_20, ll20_20, lam1_4_4,
    square20_20, rightLambda20_20, lambda_A_row20, ap1_0_4, ap1_1_4, ap1_2_4, ap1_3_4, ap1_4_4, ap1_5_4, ap1_6_4, ap1_7_4, ap1_8_4, ap1_9_4, bp1_4, lam1_0_4, lam1_1_4, lam1_2_4, lam1_3_4, lam1_4_4, lam1_5_4, lam1_6_4, lam1_7_4, lam1_8_4, lam1_9_4, Matrix.one_apply]
  rw [table44]
  simp only [av_0_4, av_1_4, av_2_4, av_3_4, av_4_0, av_4_1, av_4_2, av_4_3, av_4_4, av_4_5, av_4_6, av_4_7, av_4_8, av_4_9, av_5_4, av_6_4, av_7_4, av_8_4, av_9_4, bv]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring


end Dense20First967
