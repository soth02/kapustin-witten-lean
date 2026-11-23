import Dense20Correction967
import Dense20PhysicalRows967
import Dense20Constants967
import Dense20Realify967
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace Dense20First967
open Dense20967
open Dense20Constants967 CPhysUnit557Rows20_21Clearing272

theorem gl20 (j : Fin 24) : (G*L) 20 j = (if j = 10 then 1 else 0)+(if j = 20 then -1 else 0) := GL_row_20 j
theorem ll20 (j : Fin 24) : (L*L) 20 j = (if j = 20 then -1 else 0) := LL_row_20 j

theorem A_mul_row20 (z : ℝ) (T : Matrix (Fin 48) (Fin 48) ℝ) (j : Fin 48) :
  (A48 z * T) 20 j = aa1 z 4 0 * T 1 j + aa1 z 4 1 * T 5 j + aa1 z 4 2 * T 10 j + aa1 z 4 3 * T 15 j + aa1 z 4 4 * T 20 j + aa1 z 4 5 * T 26 j + aa1 z 4 6 * T 28 j + aa1 z 4 7 * T 35 j + aa1 z 4 8 * T 36 j + aa1 z 4 9 * T 43 j := by
  simp only [Matrix.mul_apply, A_row20, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem lambda_A_row20 (z : ℝ) (j : Fin 48) :
  (Λ * A48 z) 20 j = (-1 / 2 : ℝ) * A48 z 10 j + (3 / 2 : ℝ) * A48 z 20 j + (1 / 2 : ℝ) * A48 z 35 j + (1 / 2 : ℝ) * A48 z 43 j := by
  simp only [Matrix.mul_apply, lambda_row20, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

set_option maxHeartbeats 800000 in
theorem q20_20 (z : ℝ) : Q z 20 20 =
  B557.pev (B557.pget B557.P_g1 4 4) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms20_20 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 20 20 = 3 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_rr]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr20_20 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 20 20 =
  2*(b z)^4+8*(b z)^2*(2*z)^2+16*(2*z)^4 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (20:Fin 24)) = _
  rw [rho_lift_rr]
  rw [N_row_20]
  norm_num [Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem il20_20 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 20 20 = -1 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (20:Fin 24)) = _
  rw [il_rr]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll20_20 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 20 20 = -1 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (20:Fin 24)) = _
  rw [rho_lift_rr]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square20_20 (z : ℝ) : (A48 z * A48 z) 20 20 =
  aa1 z 4 0 * aa1 z 0 4 + aa1 z 4 1 * aa1 z 1 4 +
  aa1 z 4 2 * aa1 z 2 4 + aa1 z 4 3 * aa1 z 3 4 +
  aa1 z 4 4 * aa1 z 4 4 + aa1 z 4 5 * aa1 z 5 4 +
  aa1 z 4 6 * aa1 z 6 4 + aa1 z 4 7 * aa1 z 7 4 +
  aa1 z 4 8 * aa1 z 8 4 + aa1 z 4 9 * aa1 z 9 4 := by
  rw [A_mul_row20]
  simp only [ap1_0_4,ap1_1_4,ap1_2_4,ap1_3_4,ap1_4_4,ap1_5_4,ap1_6_4,ap1_7_4,ap1_8_4,ap1_9_4]

theorem rightLambda20_20 (z : ℝ) : (A48 z * Λ) 20 20 =
  aa1 z 4 0 * Λ 1 20 + aa1 z 4 1 * Λ 5 20 +
  aa1 z 4 2 * Λ 10 20 + aa1 z 4 3 * Λ 15 20 +
  aa1 z 4 4 * Λ 20 20 + aa1 z 4 5 * Λ 26 20 +
  aa1 z 4 6 * Λ 28 20 + aa1 z 4 7 * Λ 35 20 +
  aa1 z 4 8 * Λ 36 20 + aa1 z 4 9 * Λ 43 20 := A_mul_row20 z Λ 20

theorem table44 : B557.pget B557.P_g1 4 4 = [195781500000000000,0,8586785494746000000,101632088178000000,152327192513266939158,1907220578126640624,1554256328621729398432,14093935090992432912,10582776675043428804996,36156334311278267024,52138562081045415069728,-188070874490463381392,195360229129514348595934,-2230845896665139896000,575273328649455414598784,-11168998726081914172608,1361318807998585570593328,-36539360600856218429376,2628324058225071566883328,-86069315660895104457024,4181505796506502447353356,-151014633384574969194208,5514196843400357069908032,-199715818005095997809952,6045152198301114279709848,-199715818005095997809952,5514196843400357069908032,-151014633384574969194208,4181505796506502447353356,-86069315660895104457024,2628324058225071566883328,-36539360600856218429376,1361318807998585570593328,-11168998726081914172608,575273328649455414598784,-2230845896665139896000,195360229129514348595934,-188070874490463381392,52138562081045415069728,36156334311278267024,10582776675043428804996,14093935090992432912,1554256328621729398432,1907220578126640624,152327192513266939158,101632088178000000,8586785494746000000,0,195781500000000000] := by decide +kernel

end Dense20First967
