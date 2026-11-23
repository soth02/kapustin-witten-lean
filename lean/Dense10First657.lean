import Dense10Diag656
import Dense10FirstPairs657
set_option autoImplicit false
open KWCPhys363 CPhysUnit557Rows10_11Clearing272 CPhysUnit557ModeBlockCompression275
open scoped Matrix BigOperators
namespace CPhysUnit557Dense10Polynomial656

theorem square_owned_10 (z : ℝ) (j : Fin 48) :
    (A48 z * A48 z) 10 j = A48 z 10 1 * A48 z 1 j + A48 z 10 5 * A48 z 5 j + A48 z 10 10 * A48 z 10 j + A48 z 10 15 * A48 z 15 j + A48 z 10 20 * A48 z 20 j + A48 z 10 26 * A48 z 26 j + A48 z 10 28 * A48 z 28 j + A48 z 10 35 * A48 z 35 j + A48 z 10 36 * A48 z 36 j + A48 z 10 43 * A48 z 43 j := by
  rw [Matrix.mul_apply, sum48]
  have hz0 : A48 z 10 0 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz2 : A48 z 10 2 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz3 : A48 z 10 3 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz4 : A48 z 10 4 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz6 : A48 z 10 6 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz7 : A48 z 10 7 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz8 : A48 z 10 8 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz9 : A48 z 10 9 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz11 : A48 z 10 11 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz12 : A48 z 10 12 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz13 : A48 z 10 13 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz14 : A48 z 10 14 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz16 : A48 z 10 16 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz17 : A48 z 10 17 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz18 : A48 z 10 18 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz19 : A48 z 10 19 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz21 : A48 z 10 21 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz22 : A48 z 10 22 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz23 : A48 z 10 23 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz24 : A48 z 10 24 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz25 : A48 z 10 25 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz27 : A48 z 10 27 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz29 : A48 z 10 29 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz30 : A48 z 10 30 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz31 : A48 z 10 31 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz32 : A48 z 10 32 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz33 : A48 z 10 33 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz34 : A48 z 10 34 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz37 : A48 z 10 37 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz38 : A48 z 10 38 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz39 : A48 z 10 39 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz40 : A48 z 10 40 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz41 : A48 z 10 41 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz42 : A48 z 10 42 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz44 : A48 z 10 44 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz45 : A48 z 10 45 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz46 : A48 z 10 46 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz47 : A48 z 10 47 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [hz0, hz2, hz3, hz4, hz6, hz7, hz8, hz9, hz11, hz12, hz13, hz14, hz16, hz17, hz18, hz19, hz21, hz22, hz23, hz24, hz25, hz27, hz29, hz30, hz31, hz32, hz33, hz34, hz37, hz38, hz39, hz40, hz41, hz42, hz44, hz45, hz46, hz47, zero_mul, mul_zero, zero_add, add_zero]

theorem lambda_owned_10 (z : ℝ) (j : Fin 48) :
    (Λ * A48 z + A48 z * Λ) 10 j = (3 / 2 : ℝ) * A48 z 10 j + (-1 / 2 : ℝ) * A48 z 35 j + (-1 / 2 : ℝ) * A48 z 43 j + (-1 / 2 : ℝ) * A48 z 20 j + A48 z 10 1 * Λ 1 j + A48 z 10 5 * Λ 5 j + A48 z 10 10 * Λ 10 j + A48 z 10 15 * Λ 15 j + A48 z 10 20 * Λ 20 j + A48 z 10 26 * Λ 26 j + A48 z 10 28 * Λ 28 j + A48 z 10 35 * Λ 35 j + A48 z 10 36 * Λ 36 j + A48 z 10 43 * Λ 43 j := by
  simp only [Matrix.add_apply, Matrix.mul_apply]
  rw [sum48, sum48]
  have hz0 : A48 z 10 0 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz2 : A48 z 10 2 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz3 : A48 z 10 3 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz4 : A48 z 10 4 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz6 : A48 z 10 6 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz7 : A48 z 10 7 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz8 : A48 z 10 8 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz9 : A48 z 10 9 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz11 : A48 z 10 11 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz12 : A48 z 10 12 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz13 : A48 z 10 13 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz14 : A48 z 10 14 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz16 : A48 z 10 16 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz17 : A48 z 10 17 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz18 : A48 z 10 18 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz19 : A48 z 10 19 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz21 : A48 z 10 21 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz22 : A48 z 10 22 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz23 : A48 z 10 23 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz24 : A48 z 10 24 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz25 : A48 z 10 25 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz27 : A48 z 10 27 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz29 : A48 z 10 29 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz30 : A48 z 10 30 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz31 : A48 z 10 31 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz32 : A48 z 10 32 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz33 : A48 z 10 33 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz34 : A48 z 10 34 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz37 : A48 z 10 37 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz38 : A48 z 10 38 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz39 : A48 z 10 39 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz40 : A48 z 10 40 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz41 : A48 z 10 41 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz42 : A48 z 10 42 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz44 : A48 z 10 44 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz45 : A48 z 10 45 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz46 : A48 z 10 46 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hz47 : A48 z 10 47 = 0 := by
    rw [a_10]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [lam_10, hz0, hz2, hz3, hz4, hz6, hz7, hz8, hz9, hz11, hz12, hz13, hz14, hz16, hz17, hz18, hz19, hz21, hz22, hz23, hz24, hz25, hz27, hz29, hz30, hz31, hz32, hz33, hz34, hz37, hz38, hz39, hz40, hz41, hz42, hz44, hz45, hz46, hz47, zero_mul, mul_zero, zero_add, add_zero]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem table_10_1 (z : ℝ) : Q z 10 1 =
    B557.pev [0, 0, -1876501251000000, -35624954682000000, 62174292837984030, -710166395110111164, 1580053284979000304, -5978771727043068708, 14206728012845671444, -24714063088032285956, 66121907740133136624, -19880414137161175004, 144106178057412715846, 362236192613619038544, -147665248769412025216, 2421327526278954990000, -2255421797542239556880, 8804043401679243825264, -8684256231607024481600, 21905731730688063915536, -20548413609481668873828, 39622379657720900488888, -33701351561315809760608, 53138245683327390382600, -39640630343844965620232, 53138245683327390382600, -33701351561315809760608, 39622379657720900488888, -20548413609481668873828, 21905731730688063915536, -8684256231607024481600, 8804043401679243825264, -2255421797542239556880, 2421327526278954990000, -147665248769412025216, 362236192613619038544, 144106178057412715846, -19880414137161175004, 66121907740133136624, -24714063088032285956, 14206728012845671444, -5978771727043068708, 1580053284979000304, -710166395110111164, 62174292837984030, -35624954682000000, -1876501251000000, 0, 0] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g1, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_10_1 (z : ℝ) : Q z 10 1 = Pclear z 10 1 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 10 1 = 0 := by
    change ZPN209.litN (2*z) (b z) 10 1 = _
    norm_num [N_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 10 1 = (0 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = _
    norm_num [mode_square_rr, gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 10 1 = (0 : ℝ) := by
    norm_num [lam_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 1 = (0 : ℝ) := by
    change ((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 1).re = _
    rw [complex_extra]
    have hgl : (G * L) 10 1 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (1 : Fin 24)
    have hL : L 10 1 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (1 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 10 1 = (0 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change (L * L) 10 1 = _
    simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using LL_row_10 (1 : Fin 24)
  have hla : (Λ * A48 z) 10 1 + (A48 z * Λ) 10 1 = (3 / 2 : ℝ) * A48 z 10 1 + (-1 / 2 : ℝ) * A48 z 35 1 + (-1 / 2 : ℝ) * A48 z 43 1 + (-1 / 2 : ℝ) * A48 z 20 1 + A48 z 10 1 * Λ 1 1 + A48 z 10 5 * Λ 5 1 + A48 z 10 10 * Λ 10 1 + A48 z 10 15 * Λ 15 1 + A48 z 10 20 * Λ 20 1 + A48 z 10 26 * Λ 26 1 + A48 z 10 28 * Λ 28 1 + A48 z 10 35 * Λ 35 1 + A48 z 10 36 * Λ 36 1 + A48 z 10 43 * Λ 43 1 := lambda_owned_10 z 1
  have hjcol (t : Fin 48) : Λ t 1 = Λ 1 t := lambda_symm t 1
  rw [table_10_1]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_10, hla]
  simp only [hjcol, lam_1]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_1_1, pairA_5_1, pairA_10_1, pairA_10_5, pairA_10_10, pairA_10_15, pairA_10_20, pairA_10_26, pairA_10_28, pairA_10_35, pairA_10_36, pairA_10_43, pairA_15_1, pairA_20_1, pairA_26_1, pairA_28_1, pairA_35_1, pairA_36_1, pairA_43_1, pairB_10_1]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

end CPhysUnit557Dense10Polynomial656
