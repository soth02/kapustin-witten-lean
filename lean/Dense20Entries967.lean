import Dense20Correction967
import Dense20PhysicalRows967
import Dense20Constants967
import Dense20Realify967
import Dense20FullCoeff1967
import Dense20FullCoeff2967
import Dense20FirstEntry967
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace Dense20Entries967
open Dense20967 Dense20FullCoeff1967 Dense20FullCoeff2967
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
theorem q20_1 (z : ℝ) : Q z 20 1 =
  B557.pev (B557.pget B557.P_g1 4 0) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms20_1 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 20 1 = 0 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_rr]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr20_1 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 20 1 =
  -(32/3:ℝ)*(b z)*(2*z)^3 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (1:Fin 24)) = _
  rw [rho_lift_rr]
  rw [N_row_20]
  norm_num [Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem il20_1 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 20 1 = 0 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (1:Fin 24)) = _
  rw [il_rr]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll20_1 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 20 1 = 0 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (1:Fin 24)) = _
  rw [rho_lift_rr]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square20_1 (z : ℝ) : (A48 z * A48 z) 20 1 = aa1 z 4 0 * aa1 z 0 0 + aa1 z 4 1 * aa1 z 1 0 + aa1 z 4 2 * aa1 z 2 0 + aa1 z 4 3 * aa1 z 3 0 + aa1 z 4 4 * aa1 z 4 0 + aa1 z 4 5 * aa1 z 5 0 + aa1 z 4 6 * aa1 z 6 0 + aa1 z 4 7 * aa1 z 7 0 + aa1 z 4 8 * aa1 z 8 0 + aa1 z 4 9 * aa1 z 9 0 := by
  rw [A_mul_row20]
  simp only [ap1_0_0,ap1_1_0,ap1_2_0,ap1_3_0,ap1_4_0,ap1_5_0,ap1_6_0,ap1_7_0,ap1_8_0,ap1_9_0]

theorem rightLambda20_1 (z : ℝ) : (A48 z * Λ) 20 1 = aa1 z 4 0 * Λ 1 1 + aa1 z 4 1 * Λ 5 1 + aa1 z 4 2 * Λ 10 1 + aa1 z 4 3 * Λ 15 1 + aa1 z 4 4 * Λ 20 1 + aa1 z 4 5 * Λ 26 1 + aa1 z 4 6 * Λ 28 1 + aa1 z 4 7 * Λ 35 1 + aa1 z 4 8 * Λ 36 1 + aa1 z 4 9 * Λ 43 1 := A_mul_row20 z Λ 1

theorem table20_1 : B557.pget B557.P_g1 4 0 = [0, 0, 1876501251000000, -7396983045318000000, -62174292837984030, -140509385604889888836, -1580053284979000304, -1257564588272956931292, -14206728012845671444, -7036263536911967714044, -66121907740133136624, -27517932225862838824996, -144106178057412715846, -79586404864613619038544, 147665248769412025216, -175274059174278954990000, 2255421797542239556880, -296891929481679243825264, 8684256231607024481600, -382015589330688063915536, 20548413609481668873828, -351717589577720900488888, 33701351561315809760608, -177976329651327390382600, 39640630343844965620232, 71699838284672609617400, 33701351561315809760608, 272472830262279099511112, 20548413609481668873828, 338204125869311936084464, 8684256231607024481600, 279283842678320756174736, 2255421797542239556880, 170431404121721045010000, 147665248769412025216, 78861932479386380961456, -144106178057412715846, 27557693054137161175004, -66121907740133136624, 7085691663088032285956, -14206728012845671444, 1269522131727043068708, -1580053284979000304, 141929718395110111164, -62174292837984030, 7468232954682000000, 1876501251000000, 0, 0] := by decide +kernel

theorem entry20_1 (z : ℝ) : Q z 20 1 = Pclear z 20 1 := by
  rw [q20_1]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr20_1, ms20_1, il20_1, ll20_1, lam1_4_0,
    square20_1, rightLambda20_1, lambda_A_row20, ap1_0_0,ap1_1_0,ap1_2_0,ap1_3_0,ap1_4_0,ap1_5_0,ap1_6_0,ap1_7_0,ap1_8_0,ap1_9_0, bp1_0, lam1_0_0,lam1_1_0,lam1_2_0,lam1_3_0,lam1_4_0,lam1_5_0,lam1_6_0,lam1_7_0,lam1_8_0,lam1_9_0, Matrix.one_apply]
  rw [table20_1]
  simp only [a1_0_0,a1_1_0,a1_2_0,a1_3_0,a1_4_0,a1_4_1,a1_4_2,a1_4_3,a1_4_4,a1_4_5,a1_4_6,a1_4_7,a1_4_8,a1_4_9,a1_5_0,a1_6_0,a1_7_0,a1_8_0,a1_9_0, b1_0]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

set_option maxHeartbeats 800000 in
theorem q20_5 (z : ℝ) : Q z 20 5 =
  B557.pev (B557.pget B557.P_g1 4 1) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms20_5 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 20 5 = 0 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_rr]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr20_5 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 20 5 =
  0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (5:Fin 24)) = _
  rw [rho_lift_rr]
  rw [N_row_20]
  norm_num [Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem il20_5 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 20 5 = 0 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (5:Fin 24)) = _
  rw [il_rr]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll20_5 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 20 5 = 0 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (5:Fin 24)) = _
  rw [rho_lift_rr]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square20_5 (z : ℝ) : (A48 z * A48 z) 20 5 = aa1 z 4 0 * aa1 z 0 1 + aa1 z 4 1 * aa1 z 1 1 + aa1 z 4 2 * aa1 z 2 1 + aa1 z 4 3 * aa1 z 3 1 + aa1 z 4 4 * aa1 z 4 1 + aa1 z 4 5 * aa1 z 5 1 + aa1 z 4 6 * aa1 z 6 1 + aa1 z 4 7 * aa1 z 7 1 + aa1 z 4 8 * aa1 z 8 1 + aa1 z 4 9 * aa1 z 9 1 := by
  rw [A_mul_row20]
  simp only [ap1_0_1,ap1_1_1,ap1_2_1,ap1_3_1,ap1_4_1,ap1_5_1,ap1_6_1,ap1_7_1,ap1_8_1,ap1_9_1]

theorem rightLambda20_5 (z : ℝ) : (A48 z * Λ) 20 5 = aa1 z 4 0 * Λ 1 5 + aa1 z 4 1 * Λ 5 5 + aa1 z 4 2 * Λ 10 5 + aa1 z 4 3 * Λ 15 5 + aa1 z 4 4 * Λ 20 5 + aa1 z 4 5 * Λ 26 5 + aa1 z 4 6 * Λ 28 5 + aa1 z 4 7 * Λ 35 5 + aa1 z 4 8 * Λ 36 5 + aa1 z 4 9 * Λ 43 5 := A_mul_row20 z Λ 5

theorem table20_5 : B557.pget B557.P_g1 4 1 = [0, 0, 1876501251000000, 35624954682000000, -62174292837984030, 710166395110111164, -1580053284979000304, 5978771727043068708, -14206728012845671444, 24714063088032285956, -66121907740133136624, 19880414137161175004, -144106178057412715846, -362236192613619038544, 147665248769412025216, -2421327526278954990000, 2255421797542239556880, -8804043401679243825264, 8684256231607024481600, -21905731730688063915536, 20548413609481668873828, -39622379657720900488888, 33701351561315809760608, -53138245683327390382600, 39640630343844965620232, -53138245683327390382600, 33701351561315809760608, -39622379657720900488888, 20548413609481668873828, -21905731730688063915536, 8684256231607024481600, -8804043401679243825264, 2255421797542239556880, -2421327526278954990000, 147665248769412025216, -362236192613619038544, -144106178057412715846, 19880414137161175004, -66121907740133136624, 24714063088032285956, -14206728012845671444, 5978771727043068708, -1580053284979000304, 710166395110111164, -62174292837984030, 35624954682000000, 1876501251000000, 0, 0] := by decide +kernel

theorem entry20_5 (z : ℝ) : Q z 20 5 = Pclear z 20 5 := by
  rw [q20_5]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr20_5, ms20_5, il20_5, ll20_5, lam1_4_1,
    square20_5, rightLambda20_5, lambda_A_row20, ap1_0_1,ap1_1_1,ap1_2_1,ap1_3_1,ap1_4_1,ap1_5_1,ap1_6_1,ap1_7_1,ap1_8_1,ap1_9_1, bp1_1, lam1_0_1,lam1_1_1,lam1_2_1,lam1_3_1,lam1_4_1,lam1_5_1,lam1_6_1,lam1_7_1,lam1_8_1,lam1_9_1, Matrix.one_apply]
  rw [table20_5]
  simp only [a1_0_1,a1_1_1,a1_2_1,a1_3_1,a1_4_0,a1_4_1,a1_4_2,a1_4_3,a1_4_4,a1_4_5,a1_4_6,a1_4_7,a1_4_8,a1_4_9,a1_5_1,a1_6_1,a1_7_1,a1_8_1,a1_9_1, b1_1]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

set_option maxHeartbeats 800000 in
theorem q20_10 (z : ℝ) : Q z 20 10 =
  B557.pev (B557.pget B557.P_g1 4 2) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms20_10 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 20 10 = -2 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_rr]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr20_10 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 20 10 =
  -2*(b z)^4-(32/3:ℝ)*(2*z)^4 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (10:Fin 24)) = _
  rw [rho_lift_rr]
  rw [N_row_20]
  norm_num [Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem il20_10 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 20 10 = 1 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (10:Fin 24)) = _
  rw [il_rr]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll20_10 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 20 10 = 0 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (10:Fin 24)) = _
  rw [rho_lift_rr]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square20_10 (z : ℝ) : (A48 z * A48 z) 20 10 = aa1 z 4 0 * aa1 z 0 2 + aa1 z 4 1 * aa1 z 1 2 + aa1 z 4 2 * aa1 z 2 2 + aa1 z 4 3 * aa1 z 3 2 + aa1 z 4 4 * aa1 z 4 2 + aa1 z 4 5 * aa1 z 5 2 + aa1 z 4 6 * aa1 z 6 2 + aa1 z 4 7 * aa1 z 7 2 + aa1 z 4 8 * aa1 z 8 2 + aa1 z 4 9 * aa1 z 9 2 := by
  rw [A_mul_row20]
  simp only [ap1_0_2,ap1_1_2,ap1_2_2,ap1_3_2,ap1_4_2,ap1_5_2,ap1_6_2,ap1_7_2,ap1_8_2,ap1_9_2]

theorem rightLambda20_10 (z : ℝ) : (A48 z * Λ) 20 10 = aa1 z 4 0 * Λ 1 10 + aa1 z 4 1 * Λ 5 10 + aa1 z 4 2 * Λ 10 10 + aa1 z 4 3 * Λ 15 10 + aa1 z 4 4 * Λ 20 10 + aa1 z 4 5 * Λ 26 10 + aa1 z 4 6 * Λ 28 10 + aa1 z 4 7 * Λ 35 10 + aa1 z 4 8 * Λ 36 10 + aa1 z 4 9 * Λ 43 10 := A_mul_row20 z Λ 10

theorem table20_10 : B557.pget B557.P_g1 4 2 = [-174201750000000000, 0, -2439371494746000000, -101632088178000000, -28064945513266939158, -1907220578126640624, -318546606621729398432, -14093935090992432912, -2692649827543428804996, -36156334311278267024, -15981912383045415069728, 188070874490463381392, -69045079870514348595934, 2230845896665139896000, -226137971131455414598784, 11168998726081914172608, -579018194342335570593328, 36539360600856218429376, -1183727893429071566883328, 86069315660895104457024, -1958474920908502447353356, 151014633384574969194208, -2642782279652357069908032, 199715818005095997809952, -2919385110884114279709848, 199715818005095997809952, -2642782279652357069908032, 151014633384574969194208, -1958474920908502447353356, 86069315660895104457024, -1183727893429071566883328, 36539360600856218429376, -579018194342335570593328, 11168998726081914172608, -226137971131455414598784, 2230845896665139896000, -69045079870514348595934, 188070874490463381392, -15981912383045415069728, -36156334311278267024, -2692649827543428804996, -14093935090992432912, -318546606621729398432, -1907220578126640624, -28064945513266939158, -101632088178000000, -2439371494746000000, 0, -174201750000000000] := by decide +kernel

theorem entry20_10 (z : ℝ) : Q z 20 10 = Pclear z 20 10 := by
  rw [q20_10]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr20_10, ms20_10, il20_10, ll20_10, lam1_4_2,
    square20_10, rightLambda20_10, lambda_A_row20, ap1_0_2,ap1_1_2,ap1_2_2,ap1_3_2,ap1_4_2,ap1_5_2,ap1_6_2,ap1_7_2,ap1_8_2,ap1_9_2, bp1_2, lam1_0_2,lam1_1_2,lam1_2_2,lam1_3_2,lam1_4_2,lam1_5_2,lam1_6_2,lam1_7_2,lam1_8_2,lam1_9_2, Matrix.one_apply]
  rw [table20_10]
  simp only [a1_0_2,a1_1_2,a1_2_2,a1_3_2,a1_4_0,a1_4_1,a1_4_2,a1_4_3,a1_4_4,a1_4_5,a1_4_6,a1_4_7,a1_4_8,a1_4_9,a1_5_2,a1_6_2,a1_7_2,a1_8_2,a1_9_2, b1_2]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

set_option maxHeartbeats 800000 in
theorem q20_15 (z : ℝ) : Q z 20 15 =
  B557.pev (B557.pget B557.P_g1 4 3) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms20_15 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 20 15 = 0 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_rr]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr20_15 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 20 15 =
  -2*(b z)^4-8*(b z)^2*(2*z)^2 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (15:Fin 24)) = _
  rw [rho_lift_rr]
  rw [N_row_20]
  norm_num [Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem il20_15 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 20 15 = 0 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (15:Fin 24)) = _
  rw [il_rr]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll20_15 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 20 15 = 0 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.castAdd 24 (15:Fin 24)) = _
  rw [rho_lift_rr]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square20_15 (z : ℝ) : (A48 z * A48 z) 20 15 = aa1 z 4 0 * aa1 z 0 3 + aa1 z 4 1 * aa1 z 1 3 + aa1 z 4 2 * aa1 z 2 3 + aa1 z 4 3 * aa1 z 3 3 + aa1 z 4 4 * aa1 z 4 3 + aa1 z 4 5 * aa1 z 5 3 + aa1 z 4 6 * aa1 z 6 3 + aa1 z 4 7 * aa1 z 7 3 + aa1 z 4 8 * aa1 z 8 3 + aa1 z 4 9 * aa1 z 9 3 := by
  rw [A_mul_row20]
  simp only [ap1_0_3,ap1_1_3,ap1_2_3,ap1_3_3,ap1_4_3,ap1_5_3,ap1_6_3,ap1_7_3,ap1_8_3,ap1_9_3]

theorem rightLambda20_15 (z : ℝ) : (A48 z * Λ) 20 15 = aa1 z 4 0 * Λ 1 15 + aa1 z 4 1 * Λ 5 15 + aa1 z 4 2 * Λ 10 15 + aa1 z 4 3 * Λ 15 15 + aa1 z 4 4 * Λ 20 15 + aa1 z 4 5 * Λ 26 15 + aa1 z 4 6 * Λ 28 15 + aa1 z 4 7 * Λ 35 15 + aa1 z 4 8 * Λ 36 15 + aa1 z 4 9 * Λ 43 15 := A_mul_row20 z Λ 15

theorem table20_15 : B557.pget B557.P_g1 4 3 = [-174201750000000000, 0, -5569324713252000000, 215994840246000000, -70855878661900847670, 4047136353213110100, -516976369666748365952, 29811930159150592716, -2483997888310879417988, 75605898610516082540, -8332933168341173141248, -404698041642426141516, -19616549779255824087934, -4745379723972842211696, -29808630483464140744320, -23681211687276343168912, -15522314002197928943152, -77328578904250672048592, 57300214434672830679424, -181923714893499186685872, 197910174204829712869300, -318942056840535714701416, 351416398794053007288704, -421628194885988116827352, 419674830712455729421672, -421628194885988116827352, 351416398794053007288704, -318942056840535714701416, 197910174204829712869300, -181923714893499186685872, 57300214434672830679424, -77328578904250672048592, -15522314002197928943152, -23681211687276343168912, -29808630483464140744320, -4745379723972842211696, -19616549779255824087934, -404698041642426141516, -8332933168341173141248, 75605898610516082540, -2483997888310879417988, 29811930159150592716, -516976369666748365952, 4047136353213110100, -70855878661900847670, 215994840246000000, -5569324713252000000, 0, -174201750000000000] := by decide +kernel

theorem entry20_15 (z : ℝ) : Q z 20 15 = Pclear z 20 15 := by
  rw [q20_15]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr20_15, ms20_15, il20_15, ll20_15, lam1_4_3,
    square20_15, rightLambda20_15, lambda_A_row20, ap1_0_3,ap1_1_3,ap1_2_3,ap1_3_3,ap1_4_3,ap1_5_3,ap1_6_3,ap1_7_3,ap1_8_3,ap1_9_3, bp1_3, lam1_0_3,lam1_1_3,lam1_2_3,lam1_3_3,lam1_4_3,lam1_5_3,lam1_6_3,lam1_7_3,lam1_8_3,lam1_9_3, Matrix.one_apply]
  rw [table20_15]
  simp only [a1_0_3,a1_1_3,a1_2_3,a1_3_3,a1_4_0,a1_4_1,a1_4_2,a1_4_3,a1_4_4,a1_4_5,a1_4_6,a1_4_7,a1_4_8,a1_4_9,a1_5_3,a1_6_3,a1_7_3,a1_8_3,a1_9_3, b1_3]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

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

theorem entry20_20 (z : ℝ) : Q z 20 20 = Pclear z 20 20 := Dense20First967.entry20_20 z

set_option maxHeartbeats 800000 in
theorem q20_26 (z : ℝ) : Q z 20 26 =
  B557.pev (B557.pget B557.P_g1 4 5) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms20_26 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 20 26 = 0 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ri]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr20_26 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 20 26 =
  0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (2:Fin 24)) = _
  rw [rho_lift_ri]

theorem il20_26 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 20 26 = 0 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (2:Fin 24)) = _
  rw [il_ri]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll20_26 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 20 26 = 0 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (2:Fin 24)) = _
  rw [rho_lift_ri]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square20_26 (z : ℝ) : (A48 z * A48 z) 20 26 = aa1 z 4 0 * aa1 z 0 5 + aa1 z 4 1 * aa1 z 1 5 + aa1 z 4 2 * aa1 z 2 5 + aa1 z 4 3 * aa1 z 3 5 + aa1 z 4 4 * aa1 z 4 5 + aa1 z 4 5 * aa1 z 5 5 + aa1 z 4 6 * aa1 z 6 5 + aa1 z 4 7 * aa1 z 7 5 + aa1 z 4 8 * aa1 z 8 5 + aa1 z 4 9 * aa1 z 9 5 := by
  rw [A_mul_row20]
  simp only [ap1_0_5,ap1_1_5,ap1_2_5,ap1_3_5,ap1_4_5,ap1_5_5,ap1_6_5,ap1_7_5,ap1_8_5,ap1_9_5]

theorem rightLambda20_26 (z : ℝ) : (A48 z * Λ) 20 26 = aa1 z 4 0 * Λ 1 26 + aa1 z 4 1 * Λ 5 26 + aa1 z 4 2 * Λ 10 26 + aa1 z 4 3 * Λ 15 26 + aa1 z 4 4 * Λ 20 26 + aa1 z 4 5 * Λ 26 26 + aa1 z 4 6 * Λ 28 26 + aa1 z 4 7 * Λ 35 26 + aa1 z 4 8 * Λ 36 26 + aa1 z 4 9 * Λ 43 26 := A_mul_row20 z Λ 26

theorem table20_26 : B557.pget B557.P_g1 4 5 = [0, 0, 1876501251000000, 35624954682000000, -62174292837984030, 710166395110111164, -1580053284979000304, 5978771727043068708, -14206728012845671444, 24714063088032285956, -66121907740133136624, 19880414137161175004, -144106178057412715846, -362236192613619038544, 147665248769412025216, -2421327526278954990000, 2255421797542239556880, -8804043401679243825264, 8684256231607024481600, -21905731730688063915536, 20548413609481668873828, -39622379657720900488888, 33701351561315809760608, -53138245683327390382600, 39640630343844965620232, -53138245683327390382600, 33701351561315809760608, -39622379657720900488888, 20548413609481668873828, -21905731730688063915536, 8684256231607024481600, -8804043401679243825264, 2255421797542239556880, -2421327526278954990000, 147665248769412025216, -362236192613619038544, -144106178057412715846, 19880414137161175004, -66121907740133136624, 24714063088032285956, -14206728012845671444, 5978771727043068708, -1580053284979000304, 710166395110111164, -62174292837984030, 35624954682000000, 1876501251000000, 0, 0] := by decide +kernel

theorem entry20_26 (z : ℝ) : Q z 20 26 = Pclear z 20 26 := by
  rw [q20_26]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr20_26, ms20_26, il20_26, ll20_26, lam1_4_5,
    square20_26, rightLambda20_26, lambda_A_row20, ap1_0_5,ap1_1_5,ap1_2_5,ap1_3_5,ap1_4_5,ap1_5_5,ap1_6_5,ap1_7_5,ap1_8_5,ap1_9_5, bp1_5, lam1_0_5,lam1_1_5,lam1_2_5,lam1_3_5,lam1_4_5,lam1_5_5,lam1_6_5,lam1_7_5,lam1_8_5,lam1_9_5, Matrix.one_apply]
  rw [table20_26]
  simp only [a1_0_5,a1_1_5,a1_2_5,a1_3_5,a1_4_0,a1_4_1,a1_4_2,a1_4_3,a1_4_4,a1_4_5,a1_4_6,a1_4_7,a1_4_8,a1_4_9,a1_5_5,a1_6_5,a1_7_5,a1_8_5,a1_9_5, b1_5]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

set_option maxHeartbeats 800000 in
theorem q20_28 (z : ℝ) : Q z 20 28 =
  B557.pev (B557.pget B557.P_g1 4 6) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms20_28 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 20 28 = 0 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ri]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr20_28 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 20 28 =
  0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (4:Fin 24)) = _
  rw [rho_lift_ri]

theorem il20_28 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 20 28 = 0 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (4:Fin 24)) = _
  rw [il_ri]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll20_28 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 20 28 = 0 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (4:Fin 24)) = _
  rw [rho_lift_ri]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square20_28 (z : ℝ) : (A48 z * A48 z) 20 28 = aa1 z 4 0 * aa1 z 0 6 + aa1 z 4 1 * aa1 z 1 6 + aa1 z 4 2 * aa1 z 2 6 + aa1 z 4 3 * aa1 z 3 6 + aa1 z 4 4 * aa1 z 4 6 + aa1 z 4 5 * aa1 z 5 6 + aa1 z 4 6 * aa1 z 6 6 + aa1 z 4 7 * aa1 z 7 6 + aa1 z 4 8 * aa1 z 8 6 + aa1 z 4 9 * aa1 z 9 6 := by
  rw [A_mul_row20]
  simp only [ap1_0_6,ap1_1_6,ap1_2_6,ap1_3_6,ap1_4_6,ap1_5_6,ap1_6_6,ap1_7_6,ap1_8_6,ap1_9_6]

theorem rightLambda20_28 (z : ℝ) : (A48 z * Λ) 20 28 = aa1 z 4 0 * Λ 1 28 + aa1 z 4 1 * Λ 5 28 + aa1 z 4 2 * Λ 10 28 + aa1 z 4 3 * Λ 15 28 + aa1 z 4 4 * Λ 20 28 + aa1 z 4 5 * Λ 26 28 + aa1 z 4 6 * Λ 28 28 + aa1 z 4 7 * Λ 35 28 + aa1 z 4 8 * Λ 36 28 + aa1 z 4 9 * Λ 43 28 := A_mul_row20 z Λ 28

theorem table20_28 : B557.pget B557.P_g1 4 6 = [0, 0, -1876501251000000, -35624954682000000, 62174292837984030, -710166395110111164, 1580053284979000304, -5978771727043068708, 14206728012845671444, -24714063088032285956, 66121907740133136624, -19880414137161175004, 144106178057412715846, 362236192613619038544, -147665248769412025216, 2421327526278954990000, -2255421797542239556880, 8804043401679243825264, -8684256231607024481600, 21905731730688063915536, -20548413609481668873828, 39622379657720900488888, -33701351561315809760608, 53138245683327390382600, -39640630343844965620232, 53138245683327390382600, -33701351561315809760608, 39622379657720900488888, -20548413609481668873828, 21905731730688063915536, -8684256231607024481600, 8804043401679243825264, -2255421797542239556880, 2421327526278954990000, -147665248769412025216, 362236192613619038544, 144106178057412715846, -19880414137161175004, 66121907740133136624, -24714063088032285956, 14206728012845671444, -5978771727043068708, 1580053284979000304, -710166395110111164, 62174292837984030, -35624954682000000, -1876501251000000, 0, 0] := by decide +kernel

theorem entry20_28 (z : ℝ) : Q z 20 28 = Pclear z 20 28 := by
  rw [q20_28]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr20_28, ms20_28, il20_28, ll20_28, lam1_4_6,
    square20_28, rightLambda20_28, lambda_A_row20, ap1_0_6,ap1_1_6,ap1_2_6,ap1_3_6,ap1_4_6,ap1_5_6,ap1_6_6,ap1_7_6,ap1_8_6,ap1_9_6, bp1_6, lam1_0_6,lam1_1_6,lam1_2_6,lam1_3_6,lam1_4_6,lam1_5_6,lam1_6_6,lam1_7_6,lam1_8_6,lam1_9_6, Matrix.one_apply]
  rw [table20_28]
  simp only [a1_0_6,a1_1_6,a1_2_6,a1_3_6,a1_4_0,a1_4_1,a1_4_2,a1_4_3,a1_4_4,a1_4_5,a1_4_6,a1_4_7,a1_4_8,a1_4_9,a1_5_6,a1_6_6,a1_7_6,a1_8_6,a1_9_6, b1_6]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

set_option maxHeartbeats 800000 in
theorem q20_35 (z : ℝ) : Q z 20 35 =
  B557.pev (B557.pget B557.P_g1 4 7) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms20_35 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 20 35 = 2 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ri]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr20_35 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 20 35 =
  0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (11:Fin 24)) = _
  rw [rho_lift_ri]

theorem il20_35 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 20 35 = 0 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (11:Fin 24)) = _
  rw [il_ri]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll20_35 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 20 35 = 0 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (11:Fin 24)) = _
  rw [rho_lift_ri]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square20_35 (z : ℝ) : (A48 z * A48 z) 20 35 = aa1 z 4 0 * aa1 z 0 7 + aa1 z 4 1 * aa1 z 1 7 + aa1 z 4 2 * aa1 z 2 7 + aa1 z 4 3 * aa1 z 3 7 + aa1 z 4 4 * aa1 z 4 7 + aa1 z 4 5 * aa1 z 5 7 + aa1 z 4 6 * aa1 z 6 7 + aa1 z 4 7 * aa1 z 7 7 + aa1 z 4 8 * aa1 z 8 7 + aa1 z 4 9 * aa1 z 9 7 := by
  rw [A_mul_row20]
  simp only [ap1_0_7,ap1_1_7,ap1_2_7,ap1_3_7,ap1_4_7,ap1_5_7,ap1_6_7,ap1_7_7,ap1_8_7,ap1_9_7]

theorem rightLambda20_35 (z : ℝ) : (A48 z * Λ) 20 35 = aa1 z 4 0 * Λ 1 35 + aa1 z 4 1 * Λ 5 35 + aa1 z 4 2 * Λ 10 35 + aa1 z 4 3 * Λ 15 35 + aa1 z 4 4 * Λ 20 35 + aa1 z 4 5 * Λ 26 35 + aa1 z 4 6 * Λ 28 35 + aa1 z 4 7 * Λ 35 35 + aa1 z 4 8 * Λ 36 35 + aa1 z 4 9 * Λ 43 35 := A_mul_row20 z Λ 35

theorem table20_35 : B557.pget B557.P_g1 4 7 = [0, 0, 1040910505254000000, -101632088178000000, 25961157486733060842, -1907220578126640624, 303092807378270601568, -14093935090992432912, 2204489543956571195004, -36156334311278267024, 11214299694954584930272, 188070874490463381392, 42463386844485651404066, 2230845896665139896000, 124380446950544585401216, 11168998726081914172608, 289274725667914429406672, 36539360600856218429376, 544618653550928433116672, 86069315660895104457024, 843322557857497552646644, 151014633384574969194208, 1088776099095642930091968, 199715818005095997809952, 1184003829948885720290152, 199715818005095997809952, 1088776099095642930091968, 151014633384574969194208, 843322557857497552646644, 86069315660895104457024, 544618653550928433116672, 36539360600856218429376, 289274725667914429406672, 11168998726081914172608, 124380446950544585401216, 2230845896665139896000, 42463386844485651404066, 188070874490463381392, 11214299694954584930272, -36156334311278267024, 2204489543956571195004, -14093935090992432912, 303092807378270601568, -1907220578126640624, 25961157486733060842, -101632088178000000, 1040910505254000000, 0, 0] := by decide +kernel

theorem entry20_35 (z : ℝ) : Q z 20 35 = Pclear z 20 35 := by
  rw [q20_35]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr20_35, ms20_35, il20_35, ll20_35, lam1_4_7,
    square20_35, rightLambda20_35, lambda_A_row20, ap1_0_7,ap1_1_7,ap1_2_7,ap1_3_7,ap1_4_7,ap1_5_7,ap1_6_7,ap1_7_7,ap1_8_7,ap1_9_7, bp1_7, lam1_0_7,lam1_1_7,lam1_2_7,lam1_3_7,lam1_4_7,lam1_5_7,lam1_6_7,lam1_7_7,lam1_8_7,lam1_9_7, Matrix.one_apply]
  rw [table20_35]
  simp only [a1_0_7,a1_1_7,a1_2_7,a1_3_7,a1_4_0,a1_4_1,a1_4_2,a1_4_3,a1_4_4,a1_4_5,a1_4_6,a1_4_7,a1_4_8,a1_4_9,a1_5_7,a1_6_7,a1_7_7,a1_8_7,a1_9_7, b1_7]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

set_option maxHeartbeats 800000 in
theorem q20_36 (z : ℝ) : Q z 20 36 =
  B557.pev (B557.pget B557.P_g1 4 8) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms20_36 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 20 36 = 0 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ri]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr20_36 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 20 36 =
  0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (12:Fin 24)) = _
  rw [rho_lift_ri]

theorem il20_36 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 20 36 = 0 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (12:Fin 24)) = _
  rw [il_ri]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll20_36 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 20 36 = 0 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (12:Fin 24)) = _
  rw [rho_lift_ri]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square20_36 (z : ℝ) : (A48 z * A48 z) 20 36 = aa1 z 4 0 * aa1 z 0 8 + aa1 z 4 1 * aa1 z 1 8 + aa1 z 4 2 * aa1 z 2 8 + aa1 z 4 3 * aa1 z 3 8 + aa1 z 4 4 * aa1 z 4 8 + aa1 z 4 5 * aa1 z 5 8 + aa1 z 4 6 * aa1 z 6 8 + aa1 z 4 7 * aa1 z 7 8 + aa1 z 4 8 * aa1 z 8 8 + aa1 z 4 9 * aa1 z 9 8 := by
  rw [A_mul_row20]
  simp only [ap1_0_8,ap1_1_8,ap1_2_8,ap1_3_8,ap1_4_8,ap1_5_8,ap1_6_8,ap1_7_8,ap1_8_8,ap1_9_8]

theorem rightLambda20_36 (z : ℝ) : (A48 z * Λ) 20 36 = aa1 z 4 0 * Λ 1 36 + aa1 z 4 1 * Λ 5 36 + aa1 z 4 2 * Λ 10 36 + aa1 z 4 3 * Λ 15 36 + aa1 z 4 4 * Λ 20 36 + aa1 z 4 5 * Λ 26 36 + aa1 z 4 6 * Λ 28 36 + aa1 z 4 7 * Λ 35 36 + aa1 z 4 8 * Λ 36 36 + aa1 z 4 9 * Λ 43 36 := A_mul_row20 z Λ 36

theorem table20_36 : B557.pget B557.P_g1 4 8 = [0, 0, -5131286748000000, -215994840246000000, 478371661900847670, -4047136353213110100, 9700873666748365952, -29811930159150592716, 75484492810879417988, -75605898610516082540, 266695336341173141248, 404698041642426141516, -17381059744175912066, 4745379723972842211696, -4825464644535859255680, 23681211687276343168912, -26171655448052071056848, 77328578904250672048592, -82507904466672830679424, 181923714893499186685872, -179454544002829712869300, 318942056840535714701416, -282995525850053007288704, 421628194885988116827352, -328972160329455729421672, 421628194885988116827352, -282995525850053007288704, 318942056840535714701416, -179454544002829712869300, 181923714893499186685872, -82507904466672830679424, 77328578904250672048592, -26171655448052071056848, 23681211687276343168912, -4825464644535859255680, 4745379723972842211696, -17381059744175912066, 404698041642426141516, 266695336341173141248, -75605898610516082540, 75484492810879417988, -29811930159150592716, 9700873666748365952, -4047136353213110100, 478371661900847670, -215994840246000000, -5131286748000000, 0, 0] := by decide +kernel

theorem entry20_36 (z : ℝ) : Q z 20 36 = Pclear z 20 36 := by
  rw [q20_36]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr20_36, ms20_36, il20_36, ll20_36, lam1_4_8,
    square20_36, rightLambda20_36, lambda_A_row20, ap1_0_8,ap1_1_8,ap1_2_8,ap1_3_8,ap1_4_8,ap1_5_8,ap1_6_8,ap1_7_8,ap1_8_8,ap1_9_8, bp1_8, lam1_0_8,lam1_1_8,lam1_2_8,lam1_3_8,lam1_4_8,lam1_5_8,lam1_6_8,lam1_7_8,lam1_8_8,lam1_9_8, Matrix.one_apply]
  rw [table20_36]
  simp only [a1_0_8,a1_1_8,a1_2_8,a1_3_8,a1_4_0,a1_4_1,a1_4_2,a1_4_3,a1_4_4,a1_4_5,a1_4_6,a1_4_7,a1_4_8,a1_4_9,a1_5_8,a1_6_8,a1_7_8,a1_8_8,a1_9_8, b1_8]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

set_option maxHeartbeats 800000 in
theorem q20_43 (z : ℝ) : Q z 20 43 =
  B557.pev (B557.pget B557.P_g1 4 9) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms20_43 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 20 43 = 2 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ri]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr20_43 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 20 43 =
  0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (19:Fin 24)) = _
  rw [rho_lift_ri]

theorem il20_43 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 20 43 = -1 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (19:Fin 24)) = _
  rw [il_ri]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll20_43 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 20 43 = 0 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.castAdd 24 (20:Fin 24)) (Fin.natAdd 24 (19:Fin 24)) = _
  rw [rho_lift_ri]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square20_43 (z : ℝ) : (A48 z * A48 z) 20 43 = aa1 z 4 0 * aa1 z 0 9 + aa1 z 4 1 * aa1 z 1 9 + aa1 z 4 2 * aa1 z 2 9 + aa1 z 4 3 * aa1 z 3 9 + aa1 z 4 4 * aa1 z 4 9 + aa1 z 4 5 * aa1 z 5 9 + aa1 z 4 6 * aa1 z 6 9 + aa1 z 4 7 * aa1 z 7 9 + aa1 z 4 8 * aa1 z 8 9 + aa1 z 4 9 * aa1 z 9 9 := by
  rw [A_mul_row20]
  simp only [ap1_0_9,ap1_1_9,ap1_2_9,ap1_3_9,ap1_4_9,ap1_5_9,ap1_6_9,ap1_7_9,ap1_8_9,ap1_9_9]

theorem rightLambda20_43 (z : ℝ) : (A48 z * Λ) 20 43 = aa1 z 4 0 * Λ 1 43 + aa1 z 4 1 * Λ 5 43 + aa1 z 4 2 * Λ 10 43 + aa1 z 4 3 * Λ 15 43 + aa1 z 4 4 * Λ 20 43 + aa1 z 4 5 * Λ 26 43 + aa1 z 4 6 * Λ 28 43 + aa1 z 4 7 * Λ 35 43 + aa1 z 4 8 * Λ 36 43 + aa1 z 4 9 * Λ 43 43 := A_mul_row20 z Λ 43

theorem table20_43 : B557.pget B557.P_g1 4 9 = [0, 0, -352703494746000000, -101632088178000000, -6556502513266939158, -1907220578126640624, -55995066621729398432, -14093935090992432912, -294724896043428804996, -36156334311278267024, -1098279995045415069728, 188070874490463381392, -3238790671514348595934, 2230845896665139896000, -8410063039455414598784, 11168998726081914172608, -20419751868085570593328, 36539360600856218429376, -45061238269071566883328, 86069315660895104457024, -83960325462502447353356, 151014633384574969194208, -124494029468357069908032, 199715818005095997809952, -142400812211114279709848, 199715818005095997809952, -124494029468357069908032, 151014633384574969194208, -83960325462502447353356, 86069315660895104457024, -45061238269071566883328, 36539360600856218429376, -20419751868085570593328, 11168998726081914172608, -8410063039455414598784, 2230845896665139896000, -3238790671514348595934, 188070874490463381392, -1098279995045415069728, -36156334311278267024, -294724896043428804996, -14093935090992432912, -55995066621729398432, -1907220578126640624, -6556502513266939158, -101632088178000000, -352703494746000000, 0, 0] := by decide +kernel

theorem entry20_43 (z : ℝ) : Q z 20 43 = Pclear z 20 43 := by
  rw [q20_43]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr20_43, ms20_43, il20_43, ll20_43, lam1_4_9,
    square20_43, rightLambda20_43, lambda_A_row20, ap1_0_9,ap1_1_9,ap1_2_9,ap1_3_9,ap1_4_9,ap1_5_9,ap1_6_9,ap1_7_9,ap1_8_9,ap1_9_9, bp1_9, lam1_0_9,lam1_1_9,lam1_2_9,lam1_3_9,lam1_4_9,lam1_5_9,lam1_6_9,lam1_7_9,lam1_8_9,lam1_9_9, Matrix.one_apply]
  rw [table20_43]
  simp only [a1_0_9,a1_1_9,a1_2_9,a1_3_9,a1_4_0,a1_4_1,a1_4_2,a1_4_3,a1_4_4,a1_4_5,a1_4_6,a1_4_7,a1_4_8,a1_4_9,a1_5_9,a1_6_9,a1_7_9,a1_8_9,a1_9_9, b1_9]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

theorem A_mul_row44 (z : ℝ) (T : Matrix (Fin 48) (Fin 48) ℝ) (j : Fin 48) :
  (A48 z * T) 44 j = aa2 z 9 0 * T 2 j + aa2 z 9 1 * T 4 j + aa2 z 9 2 * T 11 j + aa2 z 9 3 * T 12 j + aa2 z 9 4 * T 19 j + aa2 z 9 5 * T 25 j + aa2 z 9 6 * T 29 j + aa2 z 9 7 * T 34 j + aa2 z 9 8 * T 39 j + aa2 z 9 9 * T 44 j := by
  simp only [Matrix.mul_apply, A_row44, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem lambda_A_row44 (z : ℝ) (j : Fin 48) :
  (Λ * A48 z) 44 j = (-1 / 2 : ℝ) * A48 z 11 j + (-1 / 2 : ℝ) * A48 z 19 j + (-1 / 2 : ℝ) * A48 z 34 j + (3 / 2 : ℝ) * A48 z 44 j := by
  simp only [Matrix.mul_apply, lambda_row44, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

set_option maxHeartbeats 800000 in
theorem q44_2 (z : ℝ) : Q z 44 2 =
  B557.pev (B557.pget B557.P_g2 9 0) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms44_2 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 44 2 = 0 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (2:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ir]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr44_2 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 44 2 =
  0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (2:Fin 24)) = _
  rw [rho_lift_ir]

theorem il44_2 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 44 2 = 0 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (2:Fin 24)) = _
  rw [il_ir]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll44_2 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 44 2 = 0 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (2:Fin 24)) = _
  rw [rho_lift_ir]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square44_2 (z : ℝ) : (A48 z * A48 z) 44 2 = aa2 z 9 0 * aa2 z 0 0 + aa2 z 9 1 * aa2 z 1 0 + aa2 z 9 2 * aa2 z 2 0 + aa2 z 9 3 * aa2 z 3 0 + aa2 z 9 4 * aa2 z 4 0 + aa2 z 9 5 * aa2 z 5 0 + aa2 z 9 6 * aa2 z 6 0 + aa2 z 9 7 * aa2 z 7 0 + aa2 z 9 8 * aa2 z 8 0 + aa2 z 9 9 * aa2 z 9 0 := by
  rw [A_mul_row44]
  simp only [ap2_0_0,ap2_1_0,ap2_2_0,ap2_3_0,ap2_4_0,ap2_5_0,ap2_6_0,ap2_7_0,ap2_8_0,ap2_9_0]

theorem rightLambda44_2 (z : ℝ) : (A48 z * Λ) 44 2 = aa2 z 9 0 * Λ 2 2 + aa2 z 9 1 * Λ 4 2 + aa2 z 9 2 * Λ 11 2 + aa2 z 9 3 * Λ 12 2 + aa2 z 9 4 * Λ 19 2 + aa2 z 9 5 * Λ 25 2 + aa2 z 9 6 * Λ 29 2 + aa2 z 9 7 * Λ 34 2 + aa2 z 9 8 * Λ 39 2 + aa2 z 9 9 * Λ 44 2 := A_mul_row44 z Λ 2

theorem table44_2 : B557.pget B557.P_g2 9 0 = [0, 0, -1876501251000000, -35624954682000000, 62174292837984030, -710166395110111164, 1580053284979000304, -5978771727043068708, 14206728012845671444, -24714063088032285956, 66121907740133136624, -19880414137161175004, 144106178057412715846, 362236192613619038544, -147665248769412025216, 2421327526278954990000, -2255421797542239556880, 8804043401679243825264, -8684256231607024481600, 21905731730688063915536, -20548413609481668873828, 39622379657720900488888, -33701351561315809760608, 53138245683327390382600, -39640630343844965620232, 53138245683327390382600, -33701351561315809760608, 39622379657720900488888, -20548413609481668873828, 21905731730688063915536, -8684256231607024481600, 8804043401679243825264, -2255421797542239556880, 2421327526278954990000, -147665248769412025216, 362236192613619038544, 144106178057412715846, -19880414137161175004, 66121907740133136624, -24714063088032285956, 14206728012845671444, -5978771727043068708, 1580053284979000304, -710166395110111164, 62174292837984030, -35624954682000000, -1876501251000000, 0, 0] := by decide +kernel

theorem entry44_2 (z : ℝ) : Q z 44 2 = Pclear z 44 2 := by
  rw [q44_2]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr44_2, ms44_2, il44_2, ll44_2, lam2_9_0,
    square44_2, rightLambda44_2, lambda_A_row44, ap2_0_0,ap2_1_0,ap2_2_0,ap2_3_0,ap2_4_0,ap2_5_0,ap2_6_0,ap2_7_0,ap2_8_0,ap2_9_0, bp2_0, lam2_0_0,lam2_1_0,lam2_2_0,lam2_3_0,lam2_4_0,lam2_5_0,lam2_6_0,lam2_7_0,lam2_8_0,lam2_9_0, Matrix.one_apply]
  rw [table44_2]
  simp only [a2_0_0,a2_1_0,a2_2_0,a2_3_0,a2_4_0,a2_5_0,a2_6_0,a2_7_0,a2_8_0,a2_9_0,a2_9_1,a2_9_2,a2_9_3,a2_9_4,a2_9_5,a2_9_6,a2_9_7,a2_9_8,a2_9_9, b2_0]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

set_option maxHeartbeats 800000 in
theorem q44_4 (z : ℝ) : Q z 44 4 =
  B557.pev (B557.pget B557.P_g2 9 1) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms44_4 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 44 4 = 0 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (4:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ir]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr44_4 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 44 4 =
  0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (4:Fin 24)) = _
  rw [rho_lift_ir]

theorem il44_4 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 44 4 = 0 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (4:Fin 24)) = _
  rw [il_ir]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll44_4 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 44 4 = 0 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (4:Fin 24)) = _
  rw [rho_lift_ir]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square44_4 (z : ℝ) : (A48 z * A48 z) 44 4 = aa2 z 9 0 * aa2 z 0 1 + aa2 z 9 1 * aa2 z 1 1 + aa2 z 9 2 * aa2 z 2 1 + aa2 z 9 3 * aa2 z 3 1 + aa2 z 9 4 * aa2 z 4 1 + aa2 z 9 5 * aa2 z 5 1 + aa2 z 9 6 * aa2 z 6 1 + aa2 z 9 7 * aa2 z 7 1 + aa2 z 9 8 * aa2 z 8 1 + aa2 z 9 9 * aa2 z 9 1 := by
  rw [A_mul_row44]
  simp only [ap2_0_1,ap2_1_1,ap2_2_1,ap2_3_1,ap2_4_1,ap2_5_1,ap2_6_1,ap2_7_1,ap2_8_1,ap2_9_1]

theorem rightLambda44_4 (z : ℝ) : (A48 z * Λ) 44 4 = aa2 z 9 0 * Λ 2 4 + aa2 z 9 1 * Λ 4 4 + aa2 z 9 2 * Λ 11 4 + aa2 z 9 3 * Λ 12 4 + aa2 z 9 4 * Λ 19 4 + aa2 z 9 5 * Λ 25 4 + aa2 z 9 6 * Λ 29 4 + aa2 z 9 7 * Λ 34 4 + aa2 z 9 8 * Λ 39 4 + aa2 z 9 9 * Λ 44 4 := A_mul_row44 z Λ 4

theorem table44_4 : B557.pget B557.P_g2 9 1 = [0, 0, 1876501251000000, 35624954682000000, -62174292837984030, 710166395110111164, -1580053284979000304, 5978771727043068708, -14206728012845671444, 24714063088032285956, -66121907740133136624, 19880414137161175004, -144106178057412715846, -362236192613619038544, 147665248769412025216, -2421327526278954990000, 2255421797542239556880, -8804043401679243825264, 8684256231607024481600, -21905731730688063915536, 20548413609481668873828, -39622379657720900488888, 33701351561315809760608, -53138245683327390382600, 39640630343844965620232, -53138245683327390382600, 33701351561315809760608, -39622379657720900488888, 20548413609481668873828, -21905731730688063915536, 8684256231607024481600, -8804043401679243825264, 2255421797542239556880, -2421327526278954990000, 147665248769412025216, -362236192613619038544, -144106178057412715846, 19880414137161175004, -66121907740133136624, 24714063088032285956, -14206728012845671444, 5978771727043068708, -1580053284979000304, 710166395110111164, -62174292837984030, 35624954682000000, 1876501251000000, 0, 0] := by decide +kernel

theorem entry44_4 (z : ℝ) : Q z 44 4 = Pclear z 44 4 := by
  rw [q44_4]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr44_4, ms44_4, il44_4, ll44_4, lam2_9_1,
    square44_4, rightLambda44_4, lambda_A_row44, ap2_0_1,ap2_1_1,ap2_2_1,ap2_3_1,ap2_4_1,ap2_5_1,ap2_6_1,ap2_7_1,ap2_8_1,ap2_9_1, bp2_1, lam2_0_1,lam2_1_1,lam2_2_1,lam2_3_1,lam2_4_1,lam2_5_1,lam2_6_1,lam2_7_1,lam2_8_1,lam2_9_1, Matrix.one_apply]
  rw [table44_4]
  simp only [a2_0_1,a2_1_1,a2_2_1,a2_3_1,a2_4_1,a2_5_1,a2_6_1,a2_7_1,a2_8_1,a2_9_0,a2_9_1,a2_9_2,a2_9_3,a2_9_4,a2_9_5,a2_9_6,a2_9_7,a2_9_8,a2_9_9, b2_1]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

set_option maxHeartbeats 800000 in
theorem q44_11 (z : ℝ) : Q z 44 11 =
  B557.pev (B557.pget B557.P_g2 9 2) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms44_11 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 44 11 = -2 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (11:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ir]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr44_11 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 44 11 =
  0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (11:Fin 24)) = _
  rw [rho_lift_ir]

theorem il44_11 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 44 11 = 0 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (11:Fin 24)) = _
  rw [il_ir]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll44_11 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 44 11 = 0 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (11:Fin 24)) = _
  rw [rho_lift_ir]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square44_11 (z : ℝ) : (A48 z * A48 z) 44 11 = aa2 z 9 0 * aa2 z 0 2 + aa2 z 9 1 * aa2 z 1 2 + aa2 z 9 2 * aa2 z 2 2 + aa2 z 9 3 * aa2 z 3 2 + aa2 z 9 4 * aa2 z 4 2 + aa2 z 9 5 * aa2 z 5 2 + aa2 z 9 6 * aa2 z 6 2 + aa2 z 9 7 * aa2 z 7 2 + aa2 z 9 8 * aa2 z 8 2 + aa2 z 9 9 * aa2 z 9 2 := by
  rw [A_mul_row44]
  simp only [ap2_0_2,ap2_1_2,ap2_2_2,ap2_3_2,ap2_4_2,ap2_5_2,ap2_6_2,ap2_7_2,ap2_8_2,ap2_9_2]

theorem rightLambda44_11 (z : ℝ) : (A48 z * Λ) 44 11 = aa2 z 9 0 * Λ 2 11 + aa2 z 9 1 * Λ 4 11 + aa2 z 9 2 * Λ 11 11 + aa2 z 9 3 * Λ 12 11 + aa2 z 9 4 * Λ 19 11 + aa2 z 9 5 * Λ 25 11 + aa2 z 9 6 * Λ 29 11 + aa2 z 9 7 * Λ 34 11 + aa2 z 9 8 * Λ 39 11 + aa2 z 9 9 * Λ 44 11 := A_mul_row44 z Λ 11

theorem table44_11 : B557.pget B557.P_g2 9 2 = [0, 0, -1040910505254000000, 101632088178000000, -25961157486733060842, 1907220578126640624, -303092807378270601568, 14093935090992432912, -2204489543956571195004, 36156334311278267024, -11214299694954584930272, -188070874490463381392, -42463386844485651404066, -2230845896665139896000, -124380446950544585401216, -11168998726081914172608, -289274725667914429406672, -36539360600856218429376, -544618653550928433116672, -86069315660895104457024, -843322557857497552646644, -151014633384574969194208, -1088776099095642930091968, -199715818005095997809952, -1184003829948885720290152, -199715818005095997809952, -1088776099095642930091968, -151014633384574969194208, -843322557857497552646644, -86069315660895104457024, -544618653550928433116672, -36539360600856218429376, -289274725667914429406672, -11168998726081914172608, -124380446950544585401216, -2230845896665139896000, -42463386844485651404066, -188070874490463381392, -11214299694954584930272, 36156334311278267024, -2204489543956571195004, 14093935090992432912, -303092807378270601568, 1907220578126640624, -25961157486733060842, 101632088178000000, -1040910505254000000, 0, 0] := by decide +kernel

theorem entry44_11 (z : ℝ) : Q z 44 11 = Pclear z 44 11 := by
  rw [q44_11]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr44_11, ms44_11, il44_11, ll44_11, lam2_9_2,
    square44_11, rightLambda44_11, lambda_A_row44, ap2_0_2,ap2_1_2,ap2_2_2,ap2_3_2,ap2_4_2,ap2_5_2,ap2_6_2,ap2_7_2,ap2_8_2,ap2_9_2, bp2_2, lam2_0_2,lam2_1_2,lam2_2_2,lam2_3_2,lam2_4_2,lam2_5_2,lam2_6_2,lam2_7_2,lam2_8_2,lam2_9_2, Matrix.one_apply]
  rw [table44_11]
  simp only [a2_0_2,a2_1_2,a2_2_2,a2_3_2,a2_4_2,a2_5_2,a2_6_2,a2_7_2,a2_8_2,a2_9_0,a2_9_1,a2_9_2,a2_9_3,a2_9_4,a2_9_5,a2_9_6,a2_9_7,a2_9_8,a2_9_9, b2_2]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

set_option maxHeartbeats 800000 in
theorem q44_12 (z : ℝ) : Q z 44 12 =
  B557.pev (B557.pget B557.P_g2 9 3) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms44_12 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 44 12 = 0 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (12:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ir]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr44_12 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 44 12 =
  0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (12:Fin 24)) = _
  rw [rho_lift_ir]

theorem il44_12 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 44 12 = 0 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (12:Fin 24)) = _
  rw [il_ir]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll44_12 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 44 12 = 0 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (12:Fin 24)) = _
  rw [rho_lift_ir]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square44_12 (z : ℝ) : (A48 z * A48 z) 44 12 = aa2 z 9 0 * aa2 z 0 3 + aa2 z 9 1 * aa2 z 1 3 + aa2 z 9 2 * aa2 z 2 3 + aa2 z 9 3 * aa2 z 3 3 + aa2 z 9 4 * aa2 z 4 3 + aa2 z 9 5 * aa2 z 5 3 + aa2 z 9 6 * aa2 z 6 3 + aa2 z 9 7 * aa2 z 7 3 + aa2 z 9 8 * aa2 z 8 3 + aa2 z 9 9 * aa2 z 9 3 := by
  rw [A_mul_row44]
  simp only [ap2_0_3,ap2_1_3,ap2_2_3,ap2_3_3,ap2_4_3,ap2_5_3,ap2_6_3,ap2_7_3,ap2_8_3,ap2_9_3]

theorem rightLambda44_12 (z : ℝ) : (A48 z * Λ) 44 12 = aa2 z 9 0 * Λ 2 12 + aa2 z 9 1 * Λ 4 12 + aa2 z 9 2 * Λ 11 12 + aa2 z 9 3 * Λ 12 12 + aa2 z 9 4 * Λ 19 12 + aa2 z 9 5 * Λ 25 12 + aa2 z 9 6 * Λ 29 12 + aa2 z 9 7 * Λ 34 12 + aa2 z 9 8 * Λ 39 12 + aa2 z 9 9 * Λ 44 12 := A_mul_row44 z Λ 12

theorem table44_12 : B557.pget B557.P_g2 9 3 = [0, 0, 5131286748000000, 215994840246000000, -478371661900847670, 4047136353213110100, -9700873666748365952, 29811930159150592716, -75484492810879417988, 75605898610516082540, -266695336341173141248, -404698041642426141516, 17381059744175912066, -4745379723972842211696, 4825464644535859255680, -23681211687276343168912, 26171655448052071056848, -77328578904250672048592, 82507904466672830679424, -181923714893499186685872, 179454544002829712869300, -318942056840535714701416, 282995525850053007288704, -421628194885988116827352, 328972160329455729421672, -421628194885988116827352, 282995525850053007288704, -318942056840535714701416, 179454544002829712869300, -181923714893499186685872, 82507904466672830679424, -77328578904250672048592, 26171655448052071056848, -23681211687276343168912, 4825464644535859255680, -4745379723972842211696, 17381059744175912066, -404698041642426141516, -266695336341173141248, 75605898610516082540, -75484492810879417988, 29811930159150592716, -9700873666748365952, 4047136353213110100, -478371661900847670, 215994840246000000, 5131286748000000, 0, 0] := by decide +kernel

theorem entry44_12 (z : ℝ) : Q z 44 12 = Pclear z 44 12 := by
  rw [q44_12]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr44_12, ms44_12, il44_12, ll44_12, lam2_9_3,
    square44_12, rightLambda44_12, lambda_A_row44, ap2_0_3,ap2_1_3,ap2_2_3,ap2_3_3,ap2_4_3,ap2_5_3,ap2_6_3,ap2_7_3,ap2_8_3,ap2_9_3, bp2_3, lam2_0_3,lam2_1_3,lam2_2_3,lam2_3_3,lam2_4_3,lam2_5_3,lam2_6_3,lam2_7_3,lam2_8_3,lam2_9_3, Matrix.one_apply]
  rw [table44_12]
  simp only [a2_0_3,a2_1_3,a2_2_3,a2_3_3,a2_4_3,a2_5_3,a2_6_3,a2_7_3,a2_8_3,a2_9_0,a2_9_1,a2_9_2,a2_9_3,a2_9_4,a2_9_5,a2_9_6,a2_9_7,a2_9_8,a2_9_9, b2_3]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

set_option maxHeartbeats 800000 in
theorem q44_19 (z : ℝ) : Q z 44 19 =
  B557.pev (B557.pget B557.P_g2 9 4) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms44_19 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 44 19 = -2 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (19:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ir]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr44_19 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 44 19 =
  0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (19:Fin 24)) = _
  rw [rho_lift_ir]

theorem il44_19 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 44 19 = 1 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (19:Fin 24)) = _
  rw [il_ir]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll44_19 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 44 19 = 0 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.castAdd 24 (19:Fin 24)) = _
  rw [rho_lift_ir]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square44_19 (z : ℝ) : (A48 z * A48 z) 44 19 = aa2 z 9 0 * aa2 z 0 4 + aa2 z 9 1 * aa2 z 1 4 + aa2 z 9 2 * aa2 z 2 4 + aa2 z 9 3 * aa2 z 3 4 + aa2 z 9 4 * aa2 z 4 4 + aa2 z 9 5 * aa2 z 5 4 + aa2 z 9 6 * aa2 z 6 4 + aa2 z 9 7 * aa2 z 7 4 + aa2 z 9 8 * aa2 z 8 4 + aa2 z 9 9 * aa2 z 9 4 := by
  rw [A_mul_row44]
  simp only [ap2_0_4,ap2_1_4,ap2_2_4,ap2_3_4,ap2_4_4,ap2_5_4,ap2_6_4,ap2_7_4,ap2_8_4,ap2_9_4]

theorem rightLambda44_19 (z : ℝ) : (A48 z * Λ) 44 19 = aa2 z 9 0 * Λ 2 19 + aa2 z 9 1 * Λ 4 19 + aa2 z 9 2 * Λ 11 19 + aa2 z 9 3 * Λ 12 19 + aa2 z 9 4 * Λ 19 19 + aa2 z 9 5 * Λ 25 19 + aa2 z 9 6 * Λ 29 19 + aa2 z 9 7 * Λ 34 19 + aa2 z 9 8 * Λ 39 19 + aa2 z 9 9 * Λ 44 19 := A_mul_row44 z Λ 19

theorem table44_19 : B557.pget B557.P_g2 9 4 = [0, 0, 352703494746000000, 101632088178000000, 6556502513266939158, 1907220578126640624, 55995066621729398432, 14093935090992432912, 294724896043428804996, 36156334311278267024, 1098279995045415069728, -188070874490463381392, 3238790671514348595934, -2230845896665139896000, 8410063039455414598784, -11168998726081914172608, 20419751868085570593328, -36539360600856218429376, 45061238269071566883328, -86069315660895104457024, 83960325462502447353356, -151014633384574969194208, 124494029468357069908032, -199715818005095997809952, 142400812211114279709848, -199715818005095997809952, 124494029468357069908032, -151014633384574969194208, 83960325462502447353356, -86069315660895104457024, 45061238269071566883328, -36539360600856218429376, 20419751868085570593328, -11168998726081914172608, 8410063039455414598784, -2230845896665139896000, 3238790671514348595934, -188070874490463381392, 1098279995045415069728, 36156334311278267024, 294724896043428804996, 14093935090992432912, 55995066621729398432, 1907220578126640624, 6556502513266939158, 101632088178000000, 352703494746000000, 0, 0] := by decide +kernel

theorem entry44_19 (z : ℝ) : Q z 44 19 = Pclear z 44 19 := by
  rw [q44_19]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr44_19, ms44_19, il44_19, ll44_19, lam2_9_4,
    square44_19, rightLambda44_19, lambda_A_row44, ap2_0_4,ap2_1_4,ap2_2_4,ap2_3_4,ap2_4_4,ap2_5_4,ap2_6_4,ap2_7_4,ap2_8_4,ap2_9_4, bp2_4, lam2_0_4,lam2_1_4,lam2_2_4,lam2_3_4,lam2_4_4,lam2_5_4,lam2_6_4,lam2_7_4,lam2_8_4,lam2_9_4, Matrix.one_apply]
  rw [table44_19]
  simp only [a2_0_4,a2_1_4,a2_2_4,a2_3_4,a2_4_4,a2_5_4,a2_6_4,a2_7_4,a2_8_4,a2_9_0,a2_9_1,a2_9_2,a2_9_3,a2_9_4,a2_9_5,a2_9_6,a2_9_7,a2_9_8,a2_9_9, b2_4]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

set_option maxHeartbeats 800000 in
theorem q44_25 (z : ℝ) : Q z 44 25 =
  B557.pev (B557.pget B557.P_g2 9 5) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms44_25 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 44 25 = 0 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (1:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ii]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr44_25 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 44 25 =
  -(32/3:ℝ)*(b z)*(2*z)^3 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (1:Fin 24)) = _
  rw [rho_lift_ii]
  rw [N_row_20]
  norm_num [Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem il44_25 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 44 25 = 0 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (1:Fin 24)) = _
  rw [il_ii]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll44_25 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 44 25 = 0 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (1:Fin 24)) = _
  rw [rho_lift_ii]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square44_25 (z : ℝ) : (A48 z * A48 z) 44 25 = aa2 z 9 0 * aa2 z 0 5 + aa2 z 9 1 * aa2 z 1 5 + aa2 z 9 2 * aa2 z 2 5 + aa2 z 9 3 * aa2 z 3 5 + aa2 z 9 4 * aa2 z 4 5 + aa2 z 9 5 * aa2 z 5 5 + aa2 z 9 6 * aa2 z 6 5 + aa2 z 9 7 * aa2 z 7 5 + aa2 z 9 8 * aa2 z 8 5 + aa2 z 9 9 * aa2 z 9 5 := by
  rw [A_mul_row44]
  simp only [ap2_0_5,ap2_1_5,ap2_2_5,ap2_3_5,ap2_4_5,ap2_5_5,ap2_6_5,ap2_7_5,ap2_8_5,ap2_9_5]

theorem rightLambda44_25 (z : ℝ) : (A48 z * Λ) 44 25 = aa2 z 9 0 * Λ 2 25 + aa2 z 9 1 * Λ 4 25 + aa2 z 9 2 * Λ 11 25 + aa2 z 9 3 * Λ 12 25 + aa2 z 9 4 * Λ 19 25 + aa2 z 9 5 * Λ 25 25 + aa2 z 9 6 * Λ 29 25 + aa2 z 9 7 * Λ 34 25 + aa2 z 9 8 * Λ 39 25 + aa2 z 9 9 * Λ 44 25 := A_mul_row44 z Λ 25

theorem table44_25 : B557.pget B557.P_g2 9 5 = [0, 0, 1876501251000000, -7396983045318000000, -62174292837984030, -140509385604889888836, -1580053284979000304, -1257564588272956931292, -14206728012845671444, -7036263536911967714044, -66121907740133136624, -27517932225862838824996, -144106178057412715846, -79586404864613619038544, 147665248769412025216, -175274059174278954990000, 2255421797542239556880, -296891929481679243825264, 8684256231607024481600, -382015589330688063915536, 20548413609481668873828, -351717589577720900488888, 33701351561315809760608, -177976329651327390382600, 39640630343844965620232, 71699838284672609617400, 33701351561315809760608, 272472830262279099511112, 20548413609481668873828, 338204125869311936084464, 8684256231607024481600, 279283842678320756174736, 2255421797542239556880, 170431404121721045010000, 147665248769412025216, 78861932479386380961456, -144106178057412715846, 27557693054137161175004, -66121907740133136624, 7085691663088032285956, -14206728012845671444, 1269522131727043068708, -1580053284979000304, 141929718395110111164, -62174292837984030, 7468232954682000000, 1876501251000000, 0, 0] := by decide +kernel

theorem entry44_25 (z : ℝ) : Q z 44 25 = Pclear z 44 25 := by
  rw [q44_25]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr44_25, ms44_25, il44_25, ll44_25, lam2_9_5,
    square44_25, rightLambda44_25, lambda_A_row44, ap2_0_5,ap2_1_5,ap2_2_5,ap2_3_5,ap2_4_5,ap2_5_5,ap2_6_5,ap2_7_5,ap2_8_5,ap2_9_5, bp2_5, lam2_0_5,lam2_1_5,lam2_2_5,lam2_3_5,lam2_4_5,lam2_5_5,lam2_6_5,lam2_7_5,lam2_8_5,lam2_9_5, Matrix.one_apply]
  rw [table44_25]
  simp only [a2_0_5,a2_1_5,a2_2_5,a2_3_5,a2_4_5,a2_5_5,a2_6_5,a2_7_5,a2_8_5,a2_9_0,a2_9_1,a2_9_2,a2_9_3,a2_9_4,a2_9_5,a2_9_6,a2_9_7,a2_9_8,a2_9_9, b2_5]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

set_option maxHeartbeats 800000 in
theorem q44_29 (z : ℝ) : Q z 44 29 =
  B557.pev (B557.pget B557.P_g2 9 6) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms44_29 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 44 29 = 0 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (5:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ii]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr44_29 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 44 29 =
  0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (5:Fin 24)) = _
  rw [rho_lift_ii]
  rw [N_row_20]
  norm_num [Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem il44_29 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 44 29 = 0 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (5:Fin 24)) = _
  rw [il_ii]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll44_29 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 44 29 = 0 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (5:Fin 24)) = _
  rw [rho_lift_ii]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square44_29 (z : ℝ) : (A48 z * A48 z) 44 29 = aa2 z 9 0 * aa2 z 0 6 + aa2 z 9 1 * aa2 z 1 6 + aa2 z 9 2 * aa2 z 2 6 + aa2 z 9 3 * aa2 z 3 6 + aa2 z 9 4 * aa2 z 4 6 + aa2 z 9 5 * aa2 z 5 6 + aa2 z 9 6 * aa2 z 6 6 + aa2 z 9 7 * aa2 z 7 6 + aa2 z 9 8 * aa2 z 8 6 + aa2 z 9 9 * aa2 z 9 6 := by
  rw [A_mul_row44]
  simp only [ap2_0_6,ap2_1_6,ap2_2_6,ap2_3_6,ap2_4_6,ap2_5_6,ap2_6_6,ap2_7_6,ap2_8_6,ap2_9_6]

theorem rightLambda44_29 (z : ℝ) : (A48 z * Λ) 44 29 = aa2 z 9 0 * Λ 2 29 + aa2 z 9 1 * Λ 4 29 + aa2 z 9 2 * Λ 11 29 + aa2 z 9 3 * Λ 12 29 + aa2 z 9 4 * Λ 19 29 + aa2 z 9 5 * Λ 25 29 + aa2 z 9 6 * Λ 29 29 + aa2 z 9 7 * Λ 34 29 + aa2 z 9 8 * Λ 39 29 + aa2 z 9 9 * Λ 44 29 := A_mul_row44 z Λ 29

theorem table44_29 : B557.pget B557.P_g2 9 6 = [0, 0, 1876501251000000, 35624954682000000, -62174292837984030, 710166395110111164, -1580053284979000304, 5978771727043068708, -14206728012845671444, 24714063088032285956, -66121907740133136624, 19880414137161175004, -144106178057412715846, -362236192613619038544, 147665248769412025216, -2421327526278954990000, 2255421797542239556880, -8804043401679243825264, 8684256231607024481600, -21905731730688063915536, 20548413609481668873828, -39622379657720900488888, 33701351561315809760608, -53138245683327390382600, 39640630343844965620232, -53138245683327390382600, 33701351561315809760608, -39622379657720900488888, 20548413609481668873828, -21905731730688063915536, 8684256231607024481600, -8804043401679243825264, 2255421797542239556880, -2421327526278954990000, 147665248769412025216, -362236192613619038544, -144106178057412715846, 19880414137161175004, -66121907740133136624, 24714063088032285956, -14206728012845671444, 5978771727043068708, -1580053284979000304, 710166395110111164, -62174292837984030, 35624954682000000, 1876501251000000, 0, 0] := by decide +kernel

theorem entry44_29 (z : ℝ) : Q z 44 29 = Pclear z 44 29 := by
  rw [q44_29]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr44_29, ms44_29, il44_29, ll44_29, lam2_9_6,
    square44_29, rightLambda44_29, lambda_A_row44, ap2_0_6,ap2_1_6,ap2_2_6,ap2_3_6,ap2_4_6,ap2_5_6,ap2_6_6,ap2_7_6,ap2_8_6,ap2_9_6, bp2_6, lam2_0_6,lam2_1_6,lam2_2_6,lam2_3_6,lam2_4_6,lam2_5_6,lam2_6_6,lam2_7_6,lam2_8_6,lam2_9_6, Matrix.one_apply]
  rw [table44_29]
  simp only [a2_0_6,a2_1_6,a2_2_6,a2_3_6,a2_4_6,a2_5_6,a2_6_6,a2_7_6,a2_8_6,a2_9_0,a2_9_1,a2_9_2,a2_9_3,a2_9_4,a2_9_5,a2_9_6,a2_9_7,a2_9_8,a2_9_9, b2_6]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

set_option maxHeartbeats 800000 in
theorem q44_34 (z : ℝ) : Q z 44 34 =
  B557.pev (B557.pget B557.P_g2 9 7) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms44_34 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 44 34 = -2 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (10:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ii]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr44_34 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 44 34 =
  -2*(b z)^4-(32/3:ℝ)*(2*z)^4 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (10:Fin 24)) = _
  rw [rho_lift_ii]
  rw [N_row_20]
  norm_num [Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem il44_34 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 44 34 = 1 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (10:Fin 24)) = _
  rw [il_ii]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll44_34 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 44 34 = 0 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (10:Fin 24)) = _
  rw [rho_lift_ii]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square44_34 (z : ℝ) : (A48 z * A48 z) 44 34 = aa2 z 9 0 * aa2 z 0 7 + aa2 z 9 1 * aa2 z 1 7 + aa2 z 9 2 * aa2 z 2 7 + aa2 z 9 3 * aa2 z 3 7 + aa2 z 9 4 * aa2 z 4 7 + aa2 z 9 5 * aa2 z 5 7 + aa2 z 9 6 * aa2 z 6 7 + aa2 z 9 7 * aa2 z 7 7 + aa2 z 9 8 * aa2 z 8 7 + aa2 z 9 9 * aa2 z 9 7 := by
  rw [A_mul_row44]
  simp only [ap2_0_7,ap2_1_7,ap2_2_7,ap2_3_7,ap2_4_7,ap2_5_7,ap2_6_7,ap2_7_7,ap2_8_7,ap2_9_7]

theorem rightLambda44_34 (z : ℝ) : (A48 z * Λ) 44 34 = aa2 z 9 0 * Λ 2 34 + aa2 z 9 1 * Λ 4 34 + aa2 z 9 2 * Λ 11 34 + aa2 z 9 3 * Λ 12 34 + aa2 z 9 4 * Λ 19 34 + aa2 z 9 5 * Λ 25 34 + aa2 z 9 6 * Λ 29 34 + aa2 z 9 7 * Λ 34 34 + aa2 z 9 8 * Λ 39 34 + aa2 z 9 9 * Λ 44 34 := A_mul_row44 z Λ 34

theorem table44_34 : B557.pget B557.P_g2 9 7 = [-174201750000000000, 0, -2439371494746000000, -101632088178000000, -28064945513266939158, -1907220578126640624, -318546606621729398432, -14093935090992432912, -2692649827543428804996, -36156334311278267024, -15981912383045415069728, 188070874490463381392, -69045079870514348595934, 2230845896665139896000, -226137971131455414598784, 11168998726081914172608, -579018194342335570593328, 36539360600856218429376, -1183727893429071566883328, 86069315660895104457024, -1958474920908502447353356, 151014633384574969194208, -2642782279652357069908032, 199715818005095997809952, -2919385110884114279709848, 199715818005095997809952, -2642782279652357069908032, 151014633384574969194208, -1958474920908502447353356, 86069315660895104457024, -1183727893429071566883328, 36539360600856218429376, -579018194342335570593328, 11168998726081914172608, -226137971131455414598784, 2230845896665139896000, -69045079870514348595934, 188070874490463381392, -15981912383045415069728, -36156334311278267024, -2692649827543428804996, -14093935090992432912, -318546606621729398432, -1907220578126640624, -28064945513266939158, -101632088178000000, -2439371494746000000, 0, -174201750000000000] := by decide +kernel

theorem entry44_34 (z : ℝ) : Q z 44 34 = Pclear z 44 34 := by
  rw [q44_34]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr44_34, ms44_34, il44_34, ll44_34, lam2_9_7,
    square44_34, rightLambda44_34, lambda_A_row44, ap2_0_7,ap2_1_7,ap2_2_7,ap2_3_7,ap2_4_7,ap2_5_7,ap2_6_7,ap2_7_7,ap2_8_7,ap2_9_7, bp2_7, lam2_0_7,lam2_1_7,lam2_2_7,lam2_3_7,lam2_4_7,lam2_5_7,lam2_6_7,lam2_7_7,lam2_8_7,lam2_9_7, Matrix.one_apply]
  rw [table44_34]
  simp only [a2_0_7,a2_1_7,a2_2_7,a2_3_7,a2_4_7,a2_5_7,a2_6_7,a2_7_7,a2_8_7,a2_9_0,a2_9_1,a2_9_2,a2_9_3,a2_9_4,a2_9_5,a2_9_6,a2_9_7,a2_9_8,a2_9_9, b2_7]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

set_option maxHeartbeats 800000 in
theorem q44_39 (z : ℝ) : Q z 44 39 =
  B557.pev (B557.pget B557.P_g2 9 8) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms44_39 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 44 39 = 0 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (15:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ii]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr44_39 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 44 39 =
  -2*(b z)^4-8*(b z)^2*(2*z)^2 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (15:Fin 24)) = _
  rw [rho_lift_ii]
  rw [N_row_20]
  norm_num [Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem il44_39 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 44 39 = 0 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (15:Fin 24)) = _
  rw [il_ii]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll44_39 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 44 39 = 0 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (15:Fin 24)) = _
  rw [rho_lift_ii]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square44_39 (z : ℝ) : (A48 z * A48 z) 44 39 = aa2 z 9 0 * aa2 z 0 8 + aa2 z 9 1 * aa2 z 1 8 + aa2 z 9 2 * aa2 z 2 8 + aa2 z 9 3 * aa2 z 3 8 + aa2 z 9 4 * aa2 z 4 8 + aa2 z 9 5 * aa2 z 5 8 + aa2 z 9 6 * aa2 z 6 8 + aa2 z 9 7 * aa2 z 7 8 + aa2 z 9 8 * aa2 z 8 8 + aa2 z 9 9 * aa2 z 9 8 := by
  rw [A_mul_row44]
  simp only [ap2_0_8,ap2_1_8,ap2_2_8,ap2_3_8,ap2_4_8,ap2_5_8,ap2_6_8,ap2_7_8,ap2_8_8,ap2_9_8]

theorem rightLambda44_39 (z : ℝ) : (A48 z * Λ) 44 39 = aa2 z 9 0 * Λ 2 39 + aa2 z 9 1 * Λ 4 39 + aa2 z 9 2 * Λ 11 39 + aa2 z 9 3 * Λ 12 39 + aa2 z 9 4 * Λ 19 39 + aa2 z 9 5 * Λ 25 39 + aa2 z 9 6 * Λ 29 39 + aa2 z 9 7 * Λ 34 39 + aa2 z 9 8 * Λ 39 39 + aa2 z 9 9 * Λ 44 39 := A_mul_row44 z Λ 39

theorem table44_39 : B557.pget B557.P_g2 9 8 = [-174201750000000000, 0, -5569324713252000000, 215994840246000000, -70855878661900847670, 4047136353213110100, -516976369666748365952, 29811930159150592716, -2483997888310879417988, 75605898610516082540, -8332933168341173141248, -404698041642426141516, -19616549779255824087934, -4745379723972842211696, -29808630483464140744320, -23681211687276343168912, -15522314002197928943152, -77328578904250672048592, 57300214434672830679424, -181923714893499186685872, 197910174204829712869300, -318942056840535714701416, 351416398794053007288704, -421628194885988116827352, 419674830712455729421672, -421628194885988116827352, 351416398794053007288704, -318942056840535714701416, 197910174204829712869300, -181923714893499186685872, 57300214434672830679424, -77328578904250672048592, -15522314002197928943152, -23681211687276343168912, -29808630483464140744320, -4745379723972842211696, -19616549779255824087934, -404698041642426141516, -8332933168341173141248, 75605898610516082540, -2483997888310879417988, 29811930159150592716, -516976369666748365952, 4047136353213110100, -70855878661900847670, 215994840246000000, -5569324713252000000, 0, -174201750000000000] := by decide +kernel

theorem entry44_39 (z : ℝ) : Q z 44 39 = Pclear z 44 39 := by
  rw [q44_39]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr44_39, ms44_39, il44_39, ll44_39, lam2_9_8,
    square44_39, rightLambda44_39, lambda_A_row44, ap2_0_8,ap2_1_8,ap2_2_8,ap2_3_8,ap2_4_8,ap2_5_8,ap2_6_8,ap2_7_8,ap2_8_8,ap2_9_8, bp2_8, lam2_0_8,lam2_1_8,lam2_2_8,lam2_3_8,lam2_4_8,lam2_5_8,lam2_6_8,lam2_7_8,lam2_8_8,lam2_9_8, Matrix.one_apply]
  rw [table44_39]
  simp only [a2_0_8,a2_1_8,a2_2_8,a2_3_8,a2_4_8,a2_5_8,a2_6_8,a2_7_8,a2_8_8,a2_9_0,a2_9_1,a2_9_2,a2_9_3,a2_9_4,a2_9_5,a2_9_6,a2_9_7,a2_9_8,a2_9_9, b2_8]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

set_option maxHeartbeats 800000 in
theorem q44_44 (z : ℝ) : Q z 44 44 =
  B557.pev (B557.pget B557.P_g2 9 9) z / 9677875000000000 := by
  simp (config := { decide := true }) [Q, idx, tab, den, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem ms44_44 : (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 44 44 = 3 := by
  change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (20:Fin 24)) = _
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ii]
  norm_num [Dense20Constants967.g1_20, Dense20Constants967.g2_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem nr44_44 (z : ℝ) :
  rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 44 44 =
  2*(b z)^4+8*(b z)^2*(2*z)^2+16*(2*z)^4 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (20:Fin 24)) = _
  rw [rho_lift_ii]
  rw [N_row_20]
  norm_num [Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem il44_44 :
  rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) 44 44 = -1 := by
  change rho (Complex.I • ((1-Complex.I • Gc)*CPhysOutputHermitianSymmetries134.lift L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (20:Fin 24)) = _
  rw [il_ii]
  norm_num [gl20, L_row_20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem ll44_44 :
  rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 44 44 = -1 := by
  rw [lift_mul]
  change rho (CPhysOutputHermitianSymmetries134.lift (L*L)) (Fin.natAdd 24 (20:Fin 24)) (Fin.natAdd 24 (20:Fin 24)) = _
  rw [rho_lift_ii]
  all_goals norm_num [ll20, Fin.ext_iff, v48_0, v48_1, v48_2, v48_3, v48_4, v48_5, v48_6, v48_7, v48_8, v48_9, v48_10, v48_11, v48_12, v48_13, v48_14, v48_15, v48_16, v48_17, v48_18, v48_19, v48_20, v48_21, v48_22, v48_23, v48_24, v48_25, v48_26, v48_27, v48_28, v48_29, v48_30, v48_31, v48_32, v48_33, v48_34, v48_35, v48_36, v48_37, v48_38, v48_39, v48_40, v48_41, v48_42, v48_43, v48_44, v48_45, v48_46, v48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23]

theorem square44_44 (z : ℝ) : (A48 z * A48 z) 44 44 = aa2 z 9 0 * aa2 z 0 9 + aa2 z 9 1 * aa2 z 1 9 + aa2 z 9 2 * aa2 z 2 9 + aa2 z 9 3 * aa2 z 3 9 + aa2 z 9 4 * aa2 z 4 9 + aa2 z 9 5 * aa2 z 5 9 + aa2 z 9 6 * aa2 z 6 9 + aa2 z 9 7 * aa2 z 7 9 + aa2 z 9 8 * aa2 z 8 9 + aa2 z 9 9 * aa2 z 9 9 := by
  rw [A_mul_row44]
  simp only [ap2_0_9,ap2_1_9,ap2_2_9,ap2_3_9,ap2_4_9,ap2_5_9,ap2_6_9,ap2_7_9,ap2_8_9,ap2_9_9]

theorem rightLambda44_44 (z : ℝ) : (A48 z * Λ) 44 44 = aa2 z 9 0 * Λ 2 44 + aa2 z 9 1 * Λ 4 44 + aa2 z 9 2 * Λ 11 44 + aa2 z 9 3 * Λ 12 44 + aa2 z 9 4 * Λ 19 44 + aa2 z 9 5 * Λ 25 44 + aa2 z 9 6 * Λ 29 44 + aa2 z 9 7 * Λ 34 44 + aa2 z 9 8 * Λ 39 44 + aa2 z 9 9 * Λ 44 44 := A_mul_row44 z Λ 44

theorem table44_44 : B557.pget B557.P_g2 9 9 = [195781500000000000, 0, 8586785494746000000, 101632088178000000, 152327192513266939158, 1907220578126640624, 1554256328621729398432, 14093935090992432912, 10582776675043428804996, 36156334311278267024, 52138562081045415069728, -188070874490463381392, 195360229129514348595934, -2230845896665139896000, 575273328649455414598784, -11168998726081914172608, 1361318807998585570593328, -36539360600856218429376, 2628324058225071566883328, -86069315660895104457024, 4181505796506502447353356, -151014633384574969194208, 5514196843400357069908032, -199715818005095997809952, 6045152198301114279709848, -199715818005095997809952, 5514196843400357069908032, -151014633384574969194208, 4181505796506502447353356, -86069315660895104457024, 2628324058225071566883328, -36539360600856218429376, 1361318807998585570593328, -11168998726081914172608, 575273328649455414598784, -2230845896665139896000, 195360229129514348595934, -188070874490463381392, 52138562081045415069728, 36156334311278267024, 10582776675043428804996, 14093935090992432912, 1554256328621729398432, 1907220578126640624, 152327192513266939158, 101632088178000000, 8586785494746000000, 0, 195781500000000000] := by decide +kernel

theorem entry44_44 (z : ℝ) : Q z 44 44 = Pclear z 44 44 := by
  rw [q44_44]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nr44_44, ms44_44, il44_44, ll44_44, lam2_9_9,
    square44_44, rightLambda44_44, lambda_A_row44, ap2_0_9,ap2_1_9,ap2_2_9,ap2_3_9,ap2_4_9,ap2_5_9,ap2_6_9,ap2_7_9,ap2_8_9,ap2_9_9, bp2_9, lam2_0_9,lam2_1_9,lam2_2_9,lam2_3_9,lam2_4_9,lam2_5_9,lam2_6_9,lam2_7_9,lam2_8_9,lam2_9_9, Matrix.one_apply]
  rw [table44_44]
  simp only [a2_0_9,a2_1_9,a2_2_9,a2_3_9,a2_4_9,a2_5_9,a2_6_9,a2_7_9,a2_8_9,a2_9_0,a2_9_1,a2_9_2,a2_9_3,a2_9_4,a2_9_5,a2_9_6,a2_9_7,a2_9_8,a2_9_9, b2_9]
  simp only [B557.pev_cons, B557.pev_nil]
  norm_num [e, d, b, k, α, δ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

end Dense20Entries967
