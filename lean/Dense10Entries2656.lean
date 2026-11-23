import Dense10Diag656
import Dense10Pairs2656
set_option autoImplicit false
open KWCPhys363 CPhysUnit557Rows10_11Clearing272 CPhysUnit557ModeBlockCompression275
open scoped Matrix BigOperators
namespace CPhysUnit557Dense10Polynomial656

theorem square_owned_34 (z : ℝ) (j : Fin 48) :
    (A48 z * A48 z) 34 j = A48 z 34 2 * A48 z 2 j + A48 z 34 4 * A48 z 4 j + A48 z 34 11 * A48 z 11 j + A48 z 34 12 * A48 z 12 j + A48 z 34 19 * A48 z 19 j + A48 z 34 25 * A48 z 25 j + A48 z 34 29 * A48 z 29 j + A48 z 34 34 * A48 z 34 j + A48 z 34 39 * A48 z 39 j + A48 z 34 44 * A48 z 44 j := by
  rw [Matrix.mul_apply, sum48]
  have hz0 : A48 z 34 0 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz1 : A48 z 34 1 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz3 : A48 z 34 3 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz5 : A48 z 34 5 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz6 : A48 z 34 6 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz7 : A48 z 34 7 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz8 : A48 z 34 8 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz9 : A48 z 34 9 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz10 : A48 z 34 10 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz13 : A48 z 34 13 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz14 : A48 z 34 14 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz15 : A48 z 34 15 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz16 : A48 z 34 16 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz17 : A48 z 34 17 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz18 : A48 z 34 18 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz20 : A48 z 34 20 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz21 : A48 z 34 21 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz22 : A48 z 34 22 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz23 : A48 z 34 23 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz24 : A48 z 34 24 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz26 : A48 z 34 26 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz27 : A48 z 34 27 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz28 : A48 z 34 28 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz30 : A48 z 34 30 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz31 : A48 z 34 31 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz32 : A48 z 34 32 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz33 : A48 z 34 33 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz35 : A48 z 34 35 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz36 : A48 z 34 36 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz37 : A48 z 34 37 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz38 : A48 z 34 38 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz40 : A48 z 34 40 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz41 : A48 z 34 41 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz42 : A48 z 34 42 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz43 : A48 z 34 43 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz45 : A48 z 34 45 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz46 : A48 z 34 46 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz47 : A48 z 34 47 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [hz0, hz1, hz3, hz5, hz6, hz7, hz8, hz9, hz10, hz13, hz14, hz15, hz16, hz17, hz18, hz20, hz21, hz22, hz23, hz24, hz26, hz27, hz28, hz30, hz31, hz32, hz33, hz35, hz36, hz37, hz38, hz40, hz41, hz42, hz43, hz45, hz46, hz47, zero_mul, mul_zero, zero_add, add_zero]

theorem lambda_owned_34 (z : ℝ) (j : Fin 48) :
    (Λ * A48 z + A48 z * Λ) 34 j = (3 / 2 : ℝ) * A48 z 34 j + (1 / 2 : ℝ) * A48 z 11 j + (1 / 2 : ℝ) * A48 z 19 j + (-1 / 2 : ℝ) * A48 z 44 j + A48 z 34 2 * Λ 2 j + A48 z 34 4 * Λ 4 j + A48 z 34 11 * Λ 11 j + A48 z 34 12 * Λ 12 j + A48 z 34 19 * Λ 19 j + A48 z 34 25 * Λ 25 j + A48 z 34 29 * Λ 29 j + A48 z 34 34 * Λ 34 j + A48 z 34 39 * Λ 39 j + A48 z 34 44 * Λ 44 j := by
  simp only [Matrix.add_apply, Matrix.mul_apply]
  rw [sum48, sum48]
  have hz0 : A48 z 34 0 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz1 : A48 z 34 1 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz3 : A48 z 34 3 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz5 : A48 z 34 5 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz6 : A48 z 34 6 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz7 : A48 z 34 7 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz8 : A48 z 34 8 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz9 : A48 z 34 9 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz10 : A48 z 34 10 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz13 : A48 z 34 13 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz14 : A48 z 34 14 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz15 : A48 z 34 15 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz16 : A48 z 34 16 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz17 : A48 z 34 17 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz18 : A48 z 34 18 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz20 : A48 z 34 20 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz21 : A48 z 34 21 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz22 : A48 z 34 22 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz23 : A48 z 34 23 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz24 : A48 z 34 24 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz26 : A48 z 34 26 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz27 : A48 z 34 27 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz28 : A48 z 34 28 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz30 : A48 z 34 30 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz31 : A48 z 34 31 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz32 : A48 z 34 32 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz33 : A48 z 34 33 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz35 : A48 z 34 35 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz36 : A48 z 34 36 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz37 : A48 z 34 37 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz38 : A48 z 34 38 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz40 : A48 z 34 40 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz41 : A48 z 34 41 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz42 : A48 z 34 42 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz43 : A48 z 34 43 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz45 : A48 z 34 45 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz46 : A48 z 34 46 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz47 : A48 z 34 47 = 0 := by
    rw [a_34]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [lam_34, hz0, hz1, hz3, hz5, hz6, hz7, hz8, hz9, hz10, hz13, hz14, hz15, hz16, hz17, hz18, hz20, hz21, hz22, hz23, hz24, hz26, hz27, hz28, hz30, hz31, hz32, hz33, hz35, hz36, hz37, hz38, hz40, hz41, hz42, hz43, hz45, hz46, hz47, zero_mul, mul_zero, zero_add, add_zero]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem table_34_2 (z : ℝ) : Q z 34 2 =
    B557.pev [0, 0, 1876501251000000, 35624954682000000, -62174292837984030, 710166395110111164, -1580053284979000304, 5978771727043068708, -14206728012845671444, 24714063088032285956, -66121907740133136624, 19880414137161175004, -144106178057412715846, -362236192613619038544, 147665248769412025216, -2421327526278954990000, 2255421797542239556880, -8804043401679243825264, 8684256231607024481600, -21905731730688063915536, 20548413609481668873828, -39622379657720900488888, 33701351561315809760608, -53138245683327390382600, 39640630343844965620232, -53138245683327390382600, 33701351561315809760608, -39622379657720900488888, 20548413609481668873828, -21905731730688063915536, 8684256231607024481600, -8804043401679243825264, 2255421797542239556880, -2421327526278954990000, 147665248769412025216, -362236192613619038544, -144106178057412715846, 19880414137161175004, -66121907740133136624, 24714063088032285956, -14206728012845671444, 5978771727043068708, -1580053284979000304, 710166395110111164, -62174292837984030, 35624954682000000, 1876501251000000, 0, 0] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g2, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_34_2 (z : ℝ) : Q z 34 2 = Pclear z 34 2 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 34 2 = 0 := by
    change ((ZPN209.litN (2*z) (b z) 10 2 : ℝ) : ℂ).im = 0
    simp
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 34 2 = (0 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = _
    rw [mode_square_ir]
    norm_num [gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 34 2 = (0 : ℝ) := by
    norm_num [lam_34, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 34 2 = (0 : ℝ) := by
    change ((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 2).im = _
    rw [complex_extra]
    have hgl : (G * L) 10 2 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (2 : Fin 24)
    have hL : L 10 2 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (2 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 34 2 = (0 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change (((L * L) 10 2 : ℝ) : ℂ).im = 0
    simp
  have hla : (Λ * A48 z) 34 2 + (A48 z * Λ) 34 2 = (3 / 2 : ℝ) * A48 z 34 2 + (1 / 2 : ℝ) * A48 z 11 2 + (1 / 2 : ℝ) * A48 z 19 2 + (-1 / 2 : ℝ) * A48 z 44 2 + A48 z 34 2 * Λ 2 2 + A48 z 34 4 * Λ 4 2 + A48 z 34 11 * Λ 11 2 + A48 z 34 12 * Λ 12 2 + A48 z 34 19 * Λ 19 2 + A48 z 34 25 * Λ 25 2 + A48 z 34 29 * Λ 29 2 + A48 z 34 34 * Λ 34 2 + A48 z 34 39 * Λ 39 2 + A48 z 34 44 * Λ 44 2 := lambda_owned_34 z 2
  have hjcol (t : Fin 48) : Λ t 2 = Λ 2 t := lambda_symm t 2
  rw [table_34_2]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_34, hla]
  simp only [hjcol, lam_2]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_2_2, pairA_2_4, pairA_2_11, pairA_2_12, pairA_2_19, pairA_2_25, pairA_2_29, pairA_2_34, pairA_2_39, pairA_2_44, pairA_4_2, pairA_4_4, pairA_4_11, pairA_4_12, pairA_4_19, pairA_4_25, pairA_4_29, pairA_4_34, pairA_4_39, pairA_4_44, pairA_11_2, pairA_11_4, pairA_11_11, pairA_11_12, pairA_11_19, pairA_11_25, pairA_11_29, pairA_11_34, pairA_11_39, pairA_11_44, pairA_12_2, pairA_12_4, pairA_12_11, pairA_12_12, pairA_12_19, pairA_12_25, pairA_12_29, pairA_12_34, pairA_12_39, pairA_12_44, pairA_19_2, pairA_19_4, pairA_19_11, pairA_19_12, pairA_19_19, pairA_19_25, pairA_19_29, pairA_19_34, pairA_19_39, pairA_19_44, pairA_25_2, pairA_25_4, pairA_25_11, pairA_25_12, pairA_25_19, pairA_25_25, pairA_25_29, pairA_25_34, pairA_25_39, pairA_25_44, pairA_29_2, pairA_29_4, pairA_29_11, pairA_29_12, pairA_29_19, pairA_29_25, pairA_29_29, pairA_29_34, pairA_29_39, pairA_29_44, pairA_34_2, pairA_34_4, pairA_34_11, pairA_34_12, pairA_34_19, pairA_34_25, pairA_34_29, pairA_34_34, pairA_34_39, pairA_34_44, pairA_39_2, pairA_39_4, pairA_39_11, pairA_39_12, pairA_39_19, pairA_39_25, pairA_39_29, pairA_39_34, pairA_39_39, pairA_39_44, pairA_44_2, pairA_44_4, pairA_44_11, pairA_44_12, pairA_44_19, pairA_44_25, pairA_44_29, pairA_44_34, pairA_44_39, pairA_44_44, pairB_34_2]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

theorem table_34_4 (z : ℝ) : Q z 34 4 =
    B557.pev [0, 0, -1876501251000000, -35624954682000000, 62174292837984030, -710166395110111164, 1580053284979000304, -5978771727043068708, 14206728012845671444, -24714063088032285956, 66121907740133136624, -19880414137161175004, 144106178057412715846, 362236192613619038544, -147665248769412025216, 2421327526278954990000, -2255421797542239556880, 8804043401679243825264, -8684256231607024481600, 21905731730688063915536, -20548413609481668873828, 39622379657720900488888, -33701351561315809760608, 53138245683327390382600, -39640630343844965620232, 53138245683327390382600, -33701351561315809760608, 39622379657720900488888, -20548413609481668873828, 21905731730688063915536, -8684256231607024481600, 8804043401679243825264, -2255421797542239556880, 2421327526278954990000, -147665248769412025216, 362236192613619038544, 144106178057412715846, -19880414137161175004, 66121907740133136624, -24714063088032285956, 14206728012845671444, -5978771727043068708, 1580053284979000304, -710166395110111164, 62174292837984030, -35624954682000000, -1876501251000000, 0, 0] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g2, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_34_4 (z : ℝ) : Q z 34 4 = Pclear z 34 4 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 34 4 = 0 := by
    change ((ZPN209.litN (2*z) (b z) 10 4 : ℝ) : ℂ).im = 0
    simp
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 34 4 = (0 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = _
    rw [mode_square_ir]
    norm_num [gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 34 4 = (0 : ℝ) := by
    norm_num [lam_34, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 34 4 = (0 : ℝ) := by
    change ((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 4).im = _
    rw [complex_extra]
    have hgl : (G * L) 10 4 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (4 : Fin 24)
    have hL : L 10 4 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (4 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 34 4 = (0 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change (((L * L) 10 4 : ℝ) : ℂ).im = 0
    simp
  have hla : (Λ * A48 z) 34 4 + (A48 z * Λ) 34 4 = (3 / 2 : ℝ) * A48 z 34 4 + (1 / 2 : ℝ) * A48 z 11 4 + (1 / 2 : ℝ) * A48 z 19 4 + (-1 / 2 : ℝ) * A48 z 44 4 + A48 z 34 2 * Λ 2 4 + A48 z 34 4 * Λ 4 4 + A48 z 34 11 * Λ 11 4 + A48 z 34 12 * Λ 12 4 + A48 z 34 19 * Λ 19 4 + A48 z 34 25 * Λ 25 4 + A48 z 34 29 * Λ 29 4 + A48 z 34 34 * Λ 34 4 + A48 z 34 39 * Λ 39 4 + A48 z 34 44 * Λ 44 4 := lambda_owned_34 z 4
  have hjcol (t : Fin 48) : Λ t 4 = Λ 4 t := lambda_symm t 4
  rw [table_34_4]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_34, hla]
  simp only [hjcol, lam_4]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_2_2, pairA_2_4, pairA_2_11, pairA_2_12, pairA_2_19, pairA_2_25, pairA_2_29, pairA_2_34, pairA_2_39, pairA_2_44, pairA_4_2, pairA_4_4, pairA_4_11, pairA_4_12, pairA_4_19, pairA_4_25, pairA_4_29, pairA_4_34, pairA_4_39, pairA_4_44, pairA_11_2, pairA_11_4, pairA_11_11, pairA_11_12, pairA_11_19, pairA_11_25, pairA_11_29, pairA_11_34, pairA_11_39, pairA_11_44, pairA_12_2, pairA_12_4, pairA_12_11, pairA_12_12, pairA_12_19, pairA_12_25, pairA_12_29, pairA_12_34, pairA_12_39, pairA_12_44, pairA_19_2, pairA_19_4, pairA_19_11, pairA_19_12, pairA_19_19, pairA_19_25, pairA_19_29, pairA_19_34, pairA_19_39, pairA_19_44, pairA_25_2, pairA_25_4, pairA_25_11, pairA_25_12, pairA_25_19, pairA_25_25, pairA_25_29, pairA_25_34, pairA_25_39, pairA_25_44, pairA_29_2, pairA_29_4, pairA_29_11, pairA_29_12, pairA_29_19, pairA_29_25, pairA_29_29, pairA_29_34, pairA_29_39, pairA_29_44, pairA_34_2, pairA_34_4, pairA_34_11, pairA_34_12, pairA_34_19, pairA_34_25, pairA_34_29, pairA_34_34, pairA_34_39, pairA_34_44, pairA_39_2, pairA_39_4, pairA_39_11, pairA_39_12, pairA_39_19, pairA_39_25, pairA_39_29, pairA_39_34, pairA_39_39, pairA_39_44, pairA_44_2, pairA_44_4, pairA_44_11, pairA_44_12, pairA_44_19, pairA_44_25, pairA_44_29, pairA_44_34, pairA_44_39, pairA_44_44, pairB_34_4]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

theorem table_34_11 (z : ℝ) : Q z 34 11 =
    B557.pev [0, 0, -352703494746000000, -101632088178000000, -6556502513266939158, -1907220578126640624, -55995066621729398432, -14093935090992432912, -294724896043428804996, -36156334311278267024, -1098279995045415069728, 188070874490463381392, -3238790671514348595934, 2230845896665139896000, -8410063039455414598784, 11168998726081914172608, -20419751868085570593328, 36539360600856218429376, -45061238269071566883328, 86069315660895104457024, -83960325462502447353356, 151014633384574969194208, -124494029468357069908032, 199715818005095997809952, -142400812211114279709848, 199715818005095997809952, -124494029468357069908032, 151014633384574969194208, -83960325462502447353356, 86069315660895104457024, -45061238269071566883328, 36539360600856218429376, -20419751868085570593328, 11168998726081914172608, -8410063039455414598784, 2230845896665139896000, -3238790671514348595934, 188070874490463381392, -1098279995045415069728, -36156334311278267024, -294724896043428804996, -14093935090992432912, -55995066621729398432, -1907220578126640624, -6556502513266939158, -101632088178000000, -352703494746000000, 0, 0] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g2, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_34_11 (z : ℝ) : Q z 34 11 = Pclear z 34 11 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 34 11 = 0 := by
    change ((ZPN209.litN (2*z) (b z) 10 11 : ℝ) : ℂ).im = 0
    simp
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 34 11 = (2 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = _
    rw [mode_square_ir]
    norm_num [gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 34 11 = (1 / 2 : ℝ) := by
    norm_num [lam_34, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 34 11 = (-1 : ℝ) := by
    change ((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 11).im = _
    rw [complex_extra]
    have hgl : (G * L) 10 11 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (11 : Fin 24)
    have hL : L 10 11 = (-1 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (11 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 34 11 = (0 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change (((L * L) 10 11 : ℝ) : ℂ).im = 0
    simp
  have hla : (Λ * A48 z) 34 11 + (A48 z * Λ) 34 11 = (3 / 2 : ℝ) * A48 z 34 11 + (1 / 2 : ℝ) * A48 z 11 11 + (1 / 2 : ℝ) * A48 z 19 11 + (-1 / 2 : ℝ) * A48 z 44 11 + A48 z 34 2 * Λ 2 11 + A48 z 34 4 * Λ 4 11 + A48 z 34 11 * Λ 11 11 + A48 z 34 12 * Λ 12 11 + A48 z 34 19 * Λ 19 11 + A48 z 34 25 * Λ 25 11 + A48 z 34 29 * Λ 29 11 + A48 z 34 34 * Λ 34 11 + A48 z 34 39 * Λ 39 11 + A48 z 34 44 * Λ 44 11 := lambda_owned_34 z 11
  have hjcol (t : Fin 48) : Λ t 11 = Λ 11 t := lambda_symm t 11
  rw [table_34_11]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_34, hla]
  simp only [hjcol, lam_11]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_2_2, pairA_2_4, pairA_2_11, pairA_2_12, pairA_2_19, pairA_2_25, pairA_2_29, pairA_2_34, pairA_2_39, pairA_2_44, pairA_4_2, pairA_4_4, pairA_4_11, pairA_4_12, pairA_4_19, pairA_4_25, pairA_4_29, pairA_4_34, pairA_4_39, pairA_4_44, pairA_11_2, pairA_11_4, pairA_11_11, pairA_11_12, pairA_11_19, pairA_11_25, pairA_11_29, pairA_11_34, pairA_11_39, pairA_11_44, pairA_12_2, pairA_12_4, pairA_12_11, pairA_12_12, pairA_12_19, pairA_12_25, pairA_12_29, pairA_12_34, pairA_12_39, pairA_12_44, pairA_19_2, pairA_19_4, pairA_19_11, pairA_19_12, pairA_19_19, pairA_19_25, pairA_19_29, pairA_19_34, pairA_19_39, pairA_19_44, pairA_25_2, pairA_25_4, pairA_25_11, pairA_25_12, pairA_25_19, pairA_25_25, pairA_25_29, pairA_25_34, pairA_25_39, pairA_25_44, pairA_29_2, pairA_29_4, pairA_29_11, pairA_29_12, pairA_29_19, pairA_29_25, pairA_29_29, pairA_29_34, pairA_29_39, pairA_29_44, pairA_34_2, pairA_34_4, pairA_34_11, pairA_34_12, pairA_34_19, pairA_34_25, pairA_34_29, pairA_34_34, pairA_34_39, pairA_34_44, pairA_39_2, pairA_39_4, pairA_39_11, pairA_39_12, pairA_39_19, pairA_39_25, pairA_39_29, pairA_39_34, pairA_39_39, pairA_39_44, pairA_44_2, pairA_44_4, pairA_44_11, pairA_44_12, pairA_44_19, pairA_44_25, pairA_44_29, pairA_44_34, pairA_44_39, pairA_44_44, pairB_34_11]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

theorem table_34_12 (z : ℝ) : Q z 34 12 =
    B557.pev [0, 0, -5131286748000000, -215994840246000000, 478371661900847670, -4047136353213110100, 9700873666748365952, -29811930159150592716, 75484492810879417988, -75605898610516082540, 266695336341173141248, 404698041642426141516, -17381059744175912066, 4745379723972842211696, -4825464644535859255680, 23681211687276343168912, -26171655448052071056848, 77328578904250672048592, -82507904466672830679424, 181923714893499186685872, -179454544002829712869300, 318942056840535714701416, -282995525850053007288704, 421628194885988116827352, -328972160329455729421672, 421628194885988116827352, -282995525850053007288704, 318942056840535714701416, -179454544002829712869300, 181923714893499186685872, -82507904466672830679424, 77328578904250672048592, -26171655448052071056848, 23681211687276343168912, -4825464644535859255680, 4745379723972842211696, -17381059744175912066, 404698041642426141516, 266695336341173141248, -75605898610516082540, 75484492810879417988, -29811930159150592716, 9700873666748365952, -4047136353213110100, 478371661900847670, -215994840246000000, -5131286748000000, 0, 0] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g2, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_34_12 (z : ℝ) : Q z 34 12 = Pclear z 34 12 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 34 12 = 0 := by
    change ((ZPN209.litN (2*z) (b z) 10 12 : ℝ) : ℂ).im = 0
    simp
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 34 12 = (0 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = _
    rw [mode_square_ir]
    norm_num [gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 34 12 = (0 : ℝ) := by
    norm_num [lam_34, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 34 12 = (0 : ℝ) := by
    change ((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 12).im = _
    rw [complex_extra]
    have hgl : (G * L) 10 12 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (12 : Fin 24)
    have hL : L 10 12 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (12 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 34 12 = (0 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change (((L * L) 10 12 : ℝ) : ℂ).im = 0
    simp
  have hla : (Λ * A48 z) 34 12 + (A48 z * Λ) 34 12 = (3 / 2 : ℝ) * A48 z 34 12 + (1 / 2 : ℝ) * A48 z 11 12 + (1 / 2 : ℝ) * A48 z 19 12 + (-1 / 2 : ℝ) * A48 z 44 12 + A48 z 34 2 * Λ 2 12 + A48 z 34 4 * Λ 4 12 + A48 z 34 11 * Λ 11 12 + A48 z 34 12 * Λ 12 12 + A48 z 34 19 * Λ 19 12 + A48 z 34 25 * Λ 25 12 + A48 z 34 29 * Λ 29 12 + A48 z 34 34 * Λ 34 12 + A48 z 34 39 * Λ 39 12 + A48 z 34 44 * Λ 44 12 := lambda_owned_34 z 12
  have hjcol (t : Fin 48) : Λ t 12 = Λ 12 t := lambda_symm t 12
  rw [table_34_12]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_34, hla]
  simp only [hjcol, lam_12]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_2_2, pairA_2_4, pairA_2_11, pairA_2_12, pairA_2_19, pairA_2_25, pairA_2_29, pairA_2_34, pairA_2_39, pairA_2_44, pairA_4_2, pairA_4_4, pairA_4_11, pairA_4_12, pairA_4_19, pairA_4_25, pairA_4_29, pairA_4_34, pairA_4_39, pairA_4_44, pairA_11_2, pairA_11_4, pairA_11_11, pairA_11_12, pairA_11_19, pairA_11_25, pairA_11_29, pairA_11_34, pairA_11_39, pairA_11_44, pairA_12_2, pairA_12_4, pairA_12_11, pairA_12_12, pairA_12_19, pairA_12_25, pairA_12_29, pairA_12_34, pairA_12_39, pairA_12_44, pairA_19_2, pairA_19_4, pairA_19_11, pairA_19_12, pairA_19_19, pairA_19_25, pairA_19_29, pairA_19_34, pairA_19_39, pairA_19_44, pairA_25_2, pairA_25_4, pairA_25_11, pairA_25_12, pairA_25_19, pairA_25_25, pairA_25_29, pairA_25_34, pairA_25_39, pairA_25_44, pairA_29_2, pairA_29_4, pairA_29_11, pairA_29_12, pairA_29_19, pairA_29_25, pairA_29_29, pairA_29_34, pairA_29_39, pairA_29_44, pairA_34_2, pairA_34_4, pairA_34_11, pairA_34_12, pairA_34_19, pairA_34_25, pairA_34_29, pairA_34_34, pairA_34_39, pairA_34_44, pairA_39_2, pairA_39_4, pairA_39_11, pairA_39_12, pairA_39_19, pairA_39_25, pairA_39_29, pairA_39_34, pairA_39_39, pairA_39_44, pairA_44_2, pairA_44_4, pairA_44_11, pairA_44_12, pairA_44_19, pairA_44_25, pairA_44_29, pairA_44_34, pairA_44_39, pairA_44_44, pairB_34_12]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

theorem table_34_19 (z : ℝ) : Q z 34 19 =
    B557.pev [0, 0, 1040910505254000000, -101632088178000000, 25961157486733060842, -1907220578126640624, 303092807378270601568, -14093935090992432912, 2204489543956571195004, -36156334311278267024, 11214299694954584930272, 188070874490463381392, 42463386844485651404066, 2230845896665139896000, 124380446950544585401216, 11168998726081914172608, 289274725667914429406672, 36539360600856218429376, 544618653550928433116672, 86069315660895104457024, 843322557857497552646644, 151014633384574969194208, 1088776099095642930091968, 199715818005095997809952, 1184003829948885720290152, 199715818005095997809952, 1088776099095642930091968, 151014633384574969194208, 843322557857497552646644, 86069315660895104457024, 544618653550928433116672, 36539360600856218429376, 289274725667914429406672, 11168998726081914172608, 124380446950544585401216, 2230845896665139896000, 42463386844485651404066, 188070874490463381392, 11214299694954584930272, -36156334311278267024, 2204489543956571195004, -14093935090992432912, 303092807378270601568, -1907220578126640624, 25961157486733060842, -101632088178000000, 1040910505254000000, 0, 0] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g2, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_34_19 (z : ℝ) : Q z 34 19 = Pclear z 34 19 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 34 19 = 0 := by
    change ((ZPN209.litN (2*z) (b z) 10 19 : ℝ) : ℂ).im = 0
    simp
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 34 19 = (2 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = _
    rw [mode_square_ir]
    norm_num [gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 34 19 = (1 / 2 : ℝ) := by
    norm_num [lam_34, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 34 19 = (0 : ℝ) := by
    change ((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 19).im = _
    rw [complex_extra]
    have hgl : (G * L) 10 19 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (19 : Fin 24)
    have hL : L 10 19 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (19 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 34 19 = (0 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change (((L * L) 10 19 : ℝ) : ℂ).im = 0
    simp
  have hla : (Λ * A48 z) 34 19 + (A48 z * Λ) 34 19 = (3 / 2 : ℝ) * A48 z 34 19 + (1 / 2 : ℝ) * A48 z 11 19 + (1 / 2 : ℝ) * A48 z 19 19 + (-1 / 2 : ℝ) * A48 z 44 19 + A48 z 34 2 * Λ 2 19 + A48 z 34 4 * Λ 4 19 + A48 z 34 11 * Λ 11 19 + A48 z 34 12 * Λ 12 19 + A48 z 34 19 * Λ 19 19 + A48 z 34 25 * Λ 25 19 + A48 z 34 29 * Λ 29 19 + A48 z 34 34 * Λ 34 19 + A48 z 34 39 * Λ 39 19 + A48 z 34 44 * Λ 44 19 := lambda_owned_34 z 19
  have hjcol (t : Fin 48) : Λ t 19 = Λ 19 t := lambda_symm t 19
  rw [table_34_19]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_34, hla]
  simp only [hjcol, lam_19]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_2_2, pairA_2_4, pairA_2_11, pairA_2_12, pairA_2_19, pairA_2_25, pairA_2_29, pairA_2_34, pairA_2_39, pairA_2_44, pairA_4_2, pairA_4_4, pairA_4_11, pairA_4_12, pairA_4_19, pairA_4_25, pairA_4_29, pairA_4_34, pairA_4_39, pairA_4_44, pairA_11_2, pairA_11_4, pairA_11_11, pairA_11_12, pairA_11_19, pairA_11_25, pairA_11_29, pairA_11_34, pairA_11_39, pairA_11_44, pairA_12_2, pairA_12_4, pairA_12_11, pairA_12_12, pairA_12_19, pairA_12_25, pairA_12_29, pairA_12_34, pairA_12_39, pairA_12_44, pairA_19_2, pairA_19_4, pairA_19_11, pairA_19_12, pairA_19_19, pairA_19_25, pairA_19_29, pairA_19_34, pairA_19_39, pairA_19_44, pairA_25_2, pairA_25_4, pairA_25_11, pairA_25_12, pairA_25_19, pairA_25_25, pairA_25_29, pairA_25_34, pairA_25_39, pairA_25_44, pairA_29_2, pairA_29_4, pairA_29_11, pairA_29_12, pairA_29_19, pairA_29_25, pairA_29_29, pairA_29_34, pairA_29_39, pairA_29_44, pairA_34_2, pairA_34_4, pairA_34_11, pairA_34_12, pairA_34_19, pairA_34_25, pairA_34_29, pairA_34_34, pairA_34_39, pairA_34_44, pairA_39_2, pairA_39_4, pairA_39_11, pairA_39_12, pairA_39_19, pairA_39_25, pairA_39_29, pairA_39_34, pairA_39_39, pairA_39_44, pairA_44_2, pairA_44_4, pairA_44_11, pairA_44_12, pairA_44_19, pairA_44_25, pairA_44_29, pairA_44_34, pairA_44_39, pairA_44_44, pairB_34_19]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

theorem table_34_25 (z : ℝ) : Q z 34 25 =
    B557.pev [0, 0, -1876501251000000, -35624954682000000, 62174292837984030, -710166395110111164, 1580053284979000304, -5978771727043068708, 14206728012845671444, -24714063088032285956, 66121907740133136624, -19880414137161175004, 144106178057412715846, 362236192613619038544, -147665248769412025216, 2421327526278954990000, -2255421797542239556880, 8804043401679243825264, -8684256231607024481600, 21905731730688063915536, -20548413609481668873828, 39622379657720900488888, -33701351561315809760608, 53138245683327390382600, -39640630343844965620232, 53138245683327390382600, -33701351561315809760608, 39622379657720900488888, -20548413609481668873828, 21905731730688063915536, -8684256231607024481600, 8804043401679243825264, -2255421797542239556880, 2421327526278954990000, -147665248769412025216, 362236192613619038544, 144106178057412715846, -19880414137161175004, 66121907740133136624, -24714063088032285956, 14206728012845671444, -5978771727043068708, 1580053284979000304, -710166395110111164, 62174292837984030, -35624954682000000, -1876501251000000, 0, 0] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g2, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_34_25 (z : ℝ) : Q z 34 25 = Pclear z 34 25 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 34 25 = 0 := by
    change ZPN209.litN (2*z) (b z) 10 1 = _
    norm_num [N_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 34 25 = (0 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = _
    rw [mode_square_ii]
    norm_num [gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 34 25 = (0 : ℝ) := by
    norm_num [lam_34, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 34 25 = (0 : ℝ) := by
    change ((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 1).re = _
    rw [complex_extra]
    have hgl : (G * L) 10 1 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (1 : Fin 24)
    have hL : L 10 1 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (1 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 34 25 = (0 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change (L * L) 10 1 = _
    simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using LL_row_10 (1 : Fin 24)
  have hla : (Λ * A48 z) 34 25 + (A48 z * Λ) 34 25 = (3 / 2 : ℝ) * A48 z 34 25 + (1 / 2 : ℝ) * A48 z 11 25 + (1 / 2 : ℝ) * A48 z 19 25 + (-1 / 2 : ℝ) * A48 z 44 25 + A48 z 34 2 * Λ 2 25 + A48 z 34 4 * Λ 4 25 + A48 z 34 11 * Λ 11 25 + A48 z 34 12 * Λ 12 25 + A48 z 34 19 * Λ 19 25 + A48 z 34 25 * Λ 25 25 + A48 z 34 29 * Λ 29 25 + A48 z 34 34 * Λ 34 25 + A48 z 34 39 * Λ 39 25 + A48 z 34 44 * Λ 44 25 := lambda_owned_34 z 25
  have hjcol (t : Fin 48) : Λ t 25 = Λ 25 t := lambda_symm t 25
  rw [table_34_25]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_34, hla]
  simp only [hjcol, lam_25]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_2_2, pairA_2_4, pairA_2_11, pairA_2_12, pairA_2_19, pairA_2_25, pairA_2_29, pairA_2_34, pairA_2_39, pairA_2_44, pairA_4_2, pairA_4_4, pairA_4_11, pairA_4_12, pairA_4_19, pairA_4_25, pairA_4_29, pairA_4_34, pairA_4_39, pairA_4_44, pairA_11_2, pairA_11_4, pairA_11_11, pairA_11_12, pairA_11_19, pairA_11_25, pairA_11_29, pairA_11_34, pairA_11_39, pairA_11_44, pairA_12_2, pairA_12_4, pairA_12_11, pairA_12_12, pairA_12_19, pairA_12_25, pairA_12_29, pairA_12_34, pairA_12_39, pairA_12_44, pairA_19_2, pairA_19_4, pairA_19_11, pairA_19_12, pairA_19_19, pairA_19_25, pairA_19_29, pairA_19_34, pairA_19_39, pairA_19_44, pairA_25_2, pairA_25_4, pairA_25_11, pairA_25_12, pairA_25_19, pairA_25_25, pairA_25_29, pairA_25_34, pairA_25_39, pairA_25_44, pairA_29_2, pairA_29_4, pairA_29_11, pairA_29_12, pairA_29_19, pairA_29_25, pairA_29_29, pairA_29_34, pairA_29_39, pairA_29_44, pairA_34_2, pairA_34_4, pairA_34_11, pairA_34_12, pairA_34_19, pairA_34_25, pairA_34_29, pairA_34_34, pairA_34_39, pairA_34_44, pairA_39_2, pairA_39_4, pairA_39_11, pairA_39_12, pairA_39_19, pairA_39_25, pairA_39_29, pairA_39_34, pairA_39_39, pairA_39_44, pairA_44_2, pairA_44_4, pairA_44_11, pairA_44_12, pairA_44_19, pairA_44_25, pairA_44_29, pairA_44_34, pairA_44_39, pairA_44_44, pairB_34_25]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

theorem table_34_29 (z : ℝ) : Q z 34 29 =
    B557.pev [0, 0, -1876501251000000, 7396983045318000000, 62174292837984030, 140509385604889888836, 1580053284979000304, 1257564588272956931292, 14206728012845671444, 7036263536911967714044, 66121907740133136624, 27517932225862838824996, 144106178057412715846, 79586404864613619038544, -147665248769412025216, 175274059174278954990000, -2255421797542239556880, 296891929481679243825264, -8684256231607024481600, 382015589330688063915536, -20548413609481668873828, 351717589577720900488888, -33701351561315809760608, 177976329651327390382600, -39640630343844965620232, -71699838284672609617400, -33701351561315809760608, -272472830262279099511112, -20548413609481668873828, -338204125869311936084464, -8684256231607024481600, -279283842678320756174736, -2255421797542239556880, -170431404121721045010000, -147665248769412025216, -78861932479386380961456, 144106178057412715846, -27557693054137161175004, 66121907740133136624, -7085691663088032285956, 14206728012845671444, -1269522131727043068708, 1580053284979000304, -141929718395110111164, 62174292837984030, -7468232954682000000, -1876501251000000, 0, 0] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g2, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_34_29 (z : ℝ) : Q z 34 29 = Pclear z 34 29 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 34 29 = (32/3 : ℝ) * ((b z) * (2*z)^3) := by
    change ZPN209.litN (2*z) (b z) 10 5 = _
    norm_num [N_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 34 29 = (0 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = _
    rw [mode_square_ii]
    norm_num [gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 34 29 = (0 : ℝ) := by
    norm_num [lam_34, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 34 29 = (0 : ℝ) := by
    change ((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 5).re = _
    rw [complex_extra]
    have hgl : (G * L) 10 5 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (5 : Fin 24)
    have hL : L 10 5 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (5 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 34 29 = (0 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change (L * L) 10 5 = _
    simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using LL_row_10 (5 : Fin 24)
  have hla : (Λ * A48 z) 34 29 + (A48 z * Λ) 34 29 = (3 / 2 : ℝ) * A48 z 34 29 + (1 / 2 : ℝ) * A48 z 11 29 + (1 / 2 : ℝ) * A48 z 19 29 + (-1 / 2 : ℝ) * A48 z 44 29 + A48 z 34 2 * Λ 2 29 + A48 z 34 4 * Λ 4 29 + A48 z 34 11 * Λ 11 29 + A48 z 34 12 * Λ 12 29 + A48 z 34 19 * Λ 19 29 + A48 z 34 25 * Λ 25 29 + A48 z 34 29 * Λ 29 29 + A48 z 34 34 * Λ 34 29 + A48 z 34 39 * Λ 39 29 + A48 z 34 44 * Λ 44 29 := lambda_owned_34 z 29
  have hjcol (t : Fin 48) : Λ t 29 = Λ 29 t := lambda_symm t 29
  rw [table_34_29]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_34, hla]
  simp only [hjcol, lam_29]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_2_2, pairA_2_4, pairA_2_11, pairA_2_12, pairA_2_19, pairA_2_25, pairA_2_29, pairA_2_34, pairA_2_39, pairA_2_44, pairA_4_2, pairA_4_4, pairA_4_11, pairA_4_12, pairA_4_19, pairA_4_25, pairA_4_29, pairA_4_34, pairA_4_39, pairA_4_44, pairA_11_2, pairA_11_4, pairA_11_11, pairA_11_12, pairA_11_19, pairA_11_25, pairA_11_29, pairA_11_34, pairA_11_39, pairA_11_44, pairA_12_2, pairA_12_4, pairA_12_11, pairA_12_12, pairA_12_19, pairA_12_25, pairA_12_29, pairA_12_34, pairA_12_39, pairA_12_44, pairA_19_2, pairA_19_4, pairA_19_11, pairA_19_12, pairA_19_19, pairA_19_25, pairA_19_29, pairA_19_34, pairA_19_39, pairA_19_44, pairA_25_2, pairA_25_4, pairA_25_11, pairA_25_12, pairA_25_19, pairA_25_25, pairA_25_29, pairA_25_34, pairA_25_39, pairA_25_44, pairA_29_2, pairA_29_4, pairA_29_11, pairA_29_12, pairA_29_19, pairA_29_25, pairA_29_29, pairA_29_34, pairA_29_39, pairA_29_44, pairA_34_2, pairA_34_4, pairA_34_11, pairA_34_12, pairA_34_19, pairA_34_25, pairA_34_29, pairA_34_34, pairA_34_39, pairA_34_44, pairA_39_2, pairA_39_4, pairA_39_11, pairA_39_12, pairA_39_19, pairA_39_25, pairA_39_29, pairA_39_34, pairA_39_39, pairA_39_44, pairA_44_2, pairA_44_4, pairA_44_11, pairA_44_12, pairA_44_19, pairA_44_25, pairA_44_29, pairA_44_34, pairA_44_39, pairA_44_44, pairB_34_29]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

theorem table_34_34 (z : ℝ) : Q z 34 34 =
    B557.pev [195781500000000000, 0, 8586785494746000000, 101632088178000000, 152327192513266939158, 1907220578126640624, 1554256328621729398432, 14093935090992432912, 10582776675043428804996, 36156334311278267024, 52138562081045415069728, -188070874490463381392, 195360229129514348595934, -2230845896665139896000, 575273328649455414598784, -11168998726081914172608, 1361318807998585570593328, -36539360600856218429376, 2628324058225071566883328, -86069315660895104457024, 4181505796506502447353356, -151014633384574969194208, 5514196843400357069908032, -199715818005095997809952, 6045152198301114279709848, -199715818005095997809952, 5514196843400357069908032, -151014633384574969194208, 4181505796506502447353356, -86069315660895104457024, 2628324058225071566883328, -36539360600856218429376, 1361318807998585570593328, -11168998726081914172608, 575273328649455414598784, -2230845896665139896000, 195360229129514348595934, -188070874490463381392, 52138562081045415069728, 36156334311278267024, 10582776675043428804996, 14093935090992432912, 1554256328621729398432, 1907220578126640624, 152327192513266939158, 101632088178000000, 8586785494746000000, 0, 195781500000000000] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g2, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_34_34 (z : ℝ) : Q z 34 34 = Pclear z 34 34 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 34 34 = 2 * (b z)^4 + 8 * ((b z)^2 * (2*z)^2) + 16 * (2*z)^4 := by
    change ZPN209.litN (2*z) (b z) 10 10 = _
    norm_num [N_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 34 34 = (3 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = _
    rw [mode_square_ii]
    norm_num [gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 34 34 = (3 / 2 : ℝ) := by
    norm_num [lam_34, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 34 34 = (-1 : ℝ) := by
    change ((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 10).re = _
    rw [complex_extra]
    have hgl : (G * L) 10 10 = (-1 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (10 : Fin 24)
    have hL : L 10 10 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (10 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 34 34 = (-1 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change (L * L) 10 10 = _
    simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using LL_row_10 (10 : Fin 24)
  have hla : (Λ * A48 z) 34 34 + (A48 z * Λ) 34 34 = (3 / 2 : ℝ) * A48 z 34 34 + (1 / 2 : ℝ) * A48 z 11 34 + (1 / 2 : ℝ) * A48 z 19 34 + (-1 / 2 : ℝ) * A48 z 44 34 + A48 z 34 2 * Λ 2 34 + A48 z 34 4 * Λ 4 34 + A48 z 34 11 * Λ 11 34 + A48 z 34 12 * Λ 12 34 + A48 z 34 19 * Λ 19 34 + A48 z 34 25 * Λ 25 34 + A48 z 34 29 * Λ 29 34 + A48 z 34 34 * Λ 34 34 + A48 z 34 39 * Λ 39 34 + A48 z 34 44 * Λ 44 34 := lambda_owned_34 z 34
  have hjcol (t : Fin 48) : Λ t 34 = Λ 34 t := lambda_symm t 34
  rw [table_34_34]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_34, hla]
  simp only [hjcol, lam_34]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_2_2, pairA_2_4, pairA_2_11, pairA_2_12, pairA_2_19, pairA_2_25, pairA_2_29, pairA_2_34, pairA_2_39, pairA_2_44, pairA_4_2, pairA_4_4, pairA_4_11, pairA_4_12, pairA_4_19, pairA_4_25, pairA_4_29, pairA_4_34, pairA_4_39, pairA_4_44, pairA_11_2, pairA_11_4, pairA_11_11, pairA_11_12, pairA_11_19, pairA_11_25, pairA_11_29, pairA_11_34, pairA_11_39, pairA_11_44, pairA_12_2, pairA_12_4, pairA_12_11, pairA_12_12, pairA_12_19, pairA_12_25, pairA_12_29, pairA_12_34, pairA_12_39, pairA_12_44, pairA_19_2, pairA_19_4, pairA_19_11, pairA_19_12, pairA_19_19, pairA_19_25, pairA_19_29, pairA_19_34, pairA_19_39, pairA_19_44, pairA_25_2, pairA_25_4, pairA_25_11, pairA_25_12, pairA_25_19, pairA_25_25, pairA_25_29, pairA_25_34, pairA_25_39, pairA_25_44, pairA_29_2, pairA_29_4, pairA_29_11, pairA_29_12, pairA_29_19, pairA_29_25, pairA_29_29, pairA_29_34, pairA_29_39, pairA_29_44, pairA_34_2, pairA_34_4, pairA_34_11, pairA_34_12, pairA_34_19, pairA_34_25, pairA_34_29, pairA_34_34, pairA_34_39, pairA_34_44, pairA_39_2, pairA_39_4, pairA_39_11, pairA_39_12, pairA_39_19, pairA_39_25, pairA_39_29, pairA_39_34, pairA_39_39, pairA_39_44, pairA_44_2, pairA_44_4, pairA_44_11, pairA_44_12, pairA_44_19, pairA_44_25, pairA_44_29, pairA_44_34, pairA_44_39, pairA_44_44, pairB_34_34]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

theorem table_34_39 (z : ℝ) : Q z 34 39 =
    B557.pev [174201750000000000, 0, 5569324713252000000, -215994840246000000, 70855878661900847670, -4047136353213110100, 516976369666748365952, -29811930159150592716, 2483997888310879417988, -75605898610516082540, 8332933168341173141248, 404698041642426141516, 19616549779255824087934, 4745379723972842211696, 29808630483464140744320, 23681211687276343168912, 15522314002197928943152, 77328578904250672048592, -57300214434672830679424, 181923714893499186685872, -197910174204829712869300, 318942056840535714701416, -351416398794053007288704, 421628194885988116827352, -419674830712455729421672, 421628194885988116827352, -351416398794053007288704, 318942056840535714701416, -197910174204829712869300, 181923714893499186685872, -57300214434672830679424, 77328578904250672048592, 15522314002197928943152, 23681211687276343168912, 29808630483464140744320, 4745379723972842211696, 19616549779255824087934, 404698041642426141516, 8332933168341173141248, -75605898610516082540, 2483997888310879417988, -29811930159150592716, 516976369666748365952, -4047136353213110100, 70855878661900847670, -215994840246000000, 5569324713252000000, 0, 174201750000000000] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g2, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_34_39 (z : ℝ) : Q z 34 39 = Pclear z 34 39 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 34 39 = 2 * (b z)^4 + 8 * ((b z)^2 * (2*z)^2) := by
    change ZPN209.litN (2*z) (b z) 10 15 = _
    norm_num [N_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 34 39 = (0 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = _
    rw [mode_square_ii]
    norm_num [gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 34 39 = (0 : ℝ) := by
    norm_num [lam_34, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 34 39 = (0 : ℝ) := by
    change ((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 15).re = _
    rw [complex_extra]
    have hgl : (G * L) 10 15 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (15 : Fin 24)
    have hL : L 10 15 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (15 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 34 39 = (0 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change (L * L) 10 15 = _
    simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using LL_row_10 (15 : Fin 24)
  have hla : (Λ * A48 z) 34 39 + (A48 z * Λ) 34 39 = (3 / 2 : ℝ) * A48 z 34 39 + (1 / 2 : ℝ) * A48 z 11 39 + (1 / 2 : ℝ) * A48 z 19 39 + (-1 / 2 : ℝ) * A48 z 44 39 + A48 z 34 2 * Λ 2 39 + A48 z 34 4 * Λ 4 39 + A48 z 34 11 * Λ 11 39 + A48 z 34 12 * Λ 12 39 + A48 z 34 19 * Λ 19 39 + A48 z 34 25 * Λ 25 39 + A48 z 34 29 * Λ 29 39 + A48 z 34 34 * Λ 34 39 + A48 z 34 39 * Λ 39 39 + A48 z 34 44 * Λ 44 39 := lambda_owned_34 z 39
  have hjcol (t : Fin 48) : Λ t 39 = Λ 39 t := lambda_symm t 39
  rw [table_34_39]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_34, hla]
  simp only [hjcol, lam_39]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_2_2, pairA_2_4, pairA_2_11, pairA_2_12, pairA_2_19, pairA_2_25, pairA_2_29, pairA_2_34, pairA_2_39, pairA_2_44, pairA_4_2, pairA_4_4, pairA_4_11, pairA_4_12, pairA_4_19, pairA_4_25, pairA_4_29, pairA_4_34, pairA_4_39, pairA_4_44, pairA_11_2, pairA_11_4, pairA_11_11, pairA_11_12, pairA_11_19, pairA_11_25, pairA_11_29, pairA_11_34, pairA_11_39, pairA_11_44, pairA_12_2, pairA_12_4, pairA_12_11, pairA_12_12, pairA_12_19, pairA_12_25, pairA_12_29, pairA_12_34, pairA_12_39, pairA_12_44, pairA_19_2, pairA_19_4, pairA_19_11, pairA_19_12, pairA_19_19, pairA_19_25, pairA_19_29, pairA_19_34, pairA_19_39, pairA_19_44, pairA_25_2, pairA_25_4, pairA_25_11, pairA_25_12, pairA_25_19, pairA_25_25, pairA_25_29, pairA_25_34, pairA_25_39, pairA_25_44, pairA_29_2, pairA_29_4, pairA_29_11, pairA_29_12, pairA_29_19, pairA_29_25, pairA_29_29, pairA_29_34, pairA_29_39, pairA_29_44, pairA_34_2, pairA_34_4, pairA_34_11, pairA_34_12, pairA_34_19, pairA_34_25, pairA_34_29, pairA_34_34, pairA_34_39, pairA_34_44, pairA_39_2, pairA_39_4, pairA_39_11, pairA_39_12, pairA_39_19, pairA_39_25, pairA_39_29, pairA_39_34, pairA_39_39, pairA_39_44, pairA_44_2, pairA_44_4, pairA_44_11, pairA_44_12, pairA_44_19, pairA_44_25, pairA_44_29, pairA_44_34, pairA_44_39, pairA_44_44, pairB_34_39]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

theorem table_34_44 (z : ℝ) : Q z 34 44 =
    B557.pev [-174201750000000000, 0, -2439371494746000000, -101632088178000000, -28064945513266939158, -1907220578126640624, -318546606621729398432, -14093935090992432912, -2692649827543428804996, -36156334311278267024, -15981912383045415069728, 188070874490463381392, -69045079870514348595934, 2230845896665139896000, -226137971131455414598784, 11168998726081914172608, -579018194342335570593328, 36539360600856218429376, -1183727893429071566883328, 86069315660895104457024, -1958474920908502447353356, 151014633384574969194208, -2642782279652357069908032, 199715818005095997809952, -2919385110884114279709848, 199715818005095997809952, -2642782279652357069908032, 151014633384574969194208, -1958474920908502447353356, 86069315660895104457024, -1183727893429071566883328, 36539360600856218429376, -579018194342335570593328, 11168998726081914172608, -226137971131455414598784, 2230845896665139896000, -69045079870514348595934, 188070874490463381392, -15981912383045415069728, -36156334311278267024, -2692649827543428804996, -14093935090992432912, -318546606621729398432, -1907220578126640624, -28064945513266939158, -101632088178000000, -2439371494746000000, 0, -174201750000000000] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g2, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_34_44 (z : ℝ) : Q z 34 44 = Pclear z 34 44 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 34 44 = -2 * (b z)^4 + (-32/3 : ℝ) * (2*z)^4 := by
    change ZPN209.litN (2*z) (b z) 10 20 = _
    norm_num [N_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 34 44 = (-2 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = _
    rw [mode_square_ii]
    norm_num [gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 34 44 = (-1 / 2 : ℝ) := by
    norm_num [lam_34, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 34 44 = (1 : ℝ) := by
    change ((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 20).re = _
    rw [complex_extra]
    have hgl : (G * L) 10 20 = (1 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (20 : Fin 24)
    have hL : L 10 20 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (20 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 34 44 = (0 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change (L * L) 10 20 = _
    simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using LL_row_10 (20 : Fin 24)
  have hla : (Λ * A48 z) 34 44 + (A48 z * Λ) 34 44 = (3 / 2 : ℝ) * A48 z 34 44 + (1 / 2 : ℝ) * A48 z 11 44 + (1 / 2 : ℝ) * A48 z 19 44 + (-1 / 2 : ℝ) * A48 z 44 44 + A48 z 34 2 * Λ 2 44 + A48 z 34 4 * Λ 4 44 + A48 z 34 11 * Λ 11 44 + A48 z 34 12 * Λ 12 44 + A48 z 34 19 * Λ 19 44 + A48 z 34 25 * Λ 25 44 + A48 z 34 29 * Λ 29 44 + A48 z 34 34 * Λ 34 44 + A48 z 34 39 * Λ 39 44 + A48 z 34 44 * Λ 44 44 := lambda_owned_34 z 44
  have hjcol (t : Fin 48) : Λ t 44 = Λ 44 t := lambda_symm t 44
  rw [table_34_44]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_34, hla]
  simp only [hjcol, lam_44]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_2_2, pairA_2_4, pairA_2_11, pairA_2_12, pairA_2_19, pairA_2_25, pairA_2_29, pairA_2_34, pairA_2_39, pairA_2_44, pairA_4_2, pairA_4_4, pairA_4_11, pairA_4_12, pairA_4_19, pairA_4_25, pairA_4_29, pairA_4_34, pairA_4_39, pairA_4_44, pairA_11_2, pairA_11_4, pairA_11_11, pairA_11_12, pairA_11_19, pairA_11_25, pairA_11_29, pairA_11_34, pairA_11_39, pairA_11_44, pairA_12_2, pairA_12_4, pairA_12_11, pairA_12_12, pairA_12_19, pairA_12_25, pairA_12_29, pairA_12_34, pairA_12_39, pairA_12_44, pairA_19_2, pairA_19_4, pairA_19_11, pairA_19_12, pairA_19_19, pairA_19_25, pairA_19_29, pairA_19_34, pairA_19_39, pairA_19_44, pairA_25_2, pairA_25_4, pairA_25_11, pairA_25_12, pairA_25_19, pairA_25_25, pairA_25_29, pairA_25_34, pairA_25_39, pairA_25_44, pairA_29_2, pairA_29_4, pairA_29_11, pairA_29_12, pairA_29_19, pairA_29_25, pairA_29_29, pairA_29_34, pairA_29_39, pairA_29_44, pairA_34_2, pairA_34_4, pairA_34_11, pairA_34_12, pairA_34_19, pairA_34_25, pairA_34_29, pairA_34_34, pairA_34_39, pairA_34_44, pairA_39_2, pairA_39_4, pairA_39_11, pairA_39_12, pairA_39_19, pairA_39_25, pairA_39_29, pairA_39_34, pairA_39_39, pairA_39_44, pairA_44_2, pairA_44_4, pairA_44_11, pairA_44_12, pairA_44_19, pairA_44_25, pairA_44_29, pairA_44_34, pairA_44_39, pairA_44_44, pairB_34_44]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

end CPhysUnit557Dense10Polynomial656
