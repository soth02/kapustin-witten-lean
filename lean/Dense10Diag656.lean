import Dense10Correction656
import Dense10Mode656
set_option autoImplicit false
open KWCPhys363 CPhysUnit557Rows10_11Clearing272 CPhysUnit557ModeBlockCompression275
open scoped Matrix BigOperators
namespace CPhysUnit557Dense10Polynomial656

theorem sum24 (f : Fin 24 → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 + (f 20 + (f 21 + (f 22 + (f 23 + (0)))))))))))))))))))))))) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23
  ring

theorem sum48_split (f : Fin (24+24) → ℝ) :
    (∑ i, f i) = (∑ i : Fin 24, f (Fin.castAdd 24 i)) +
      (∑ i : Fin 24, f (Fin.natAdd 24 i)) := by
  exact Fin.sum_univ_add f

theorem sum48 (f : Fin 48 → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 := by
  rw [sum48_split, sum24, sum24]
  change (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23) + (f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47
  ring

theorem lambda_symm (i j : Fin 48) : Λ i j = Λ j i := by
  exact congrFun (congrFun CPhysUnitLambda145.Lambda_symmetric j) i

theorem complex_extra (i j : Fin 24) :
    (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) i j =
      ((G * L) i j : ℂ) + Complex.I * (L i j : ℂ) := by
  change (Complex.I • ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) *
    CPhysOutputHermitianSymmetries134.lift L)) i j = _
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  rw [← CPhysOutputHermitianSymmetries134.lift_mul]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  ring_nf <;> simp [Complex.I_sq] <;> ring


theorem av_10_1 (z : ℝ) : A48 z 10 1 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [a_10]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem av_10_5 (z : ℝ) : A48 z 10 5 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [a_10]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem av_10_10 (z : ℝ) : A48 z 10 10 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [a_10]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem av_10_15 (z : ℝ) : A48 z 10 15 = (-20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [a_10]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem av_10_20 (z : ℝ) : A48 z 10 20 = (-4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [a_10]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem av_10_26 (z : ℝ) : A48 z 10 26 = (-4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (-3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (-7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (-3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (-1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [a_10]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem av_10_28 (z : ℝ) : A48 z 10 28 = (4141 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (3469 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-303 / 200000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (7 / 15625 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-59 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (3 / 100000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-7 / 1000000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (1 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [a_10]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem av_10_35 (z : ℝ) : A48 z 10 35 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [a_10]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem av_10_36 (z : ℝ) : A48 z 10 36 = (20653 / 500000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (21171 / 1000000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-9099 / 1000000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (2707 / 1000000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-361 / 500000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (37 / 200000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-23 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 250000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [a_10]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem av_10_43 (z : ℝ) : A48 z 10 43 = (4859 / 250000 : ℝ) * (e z) ^ 0 * (d z) ^ 7 + (1243 / 125000 : ℝ) * (e z) ^ 1 * (d z) ^ 6 + (-2141 / 500000 : ℝ) * (e z) ^ 2 * (d z) ^ 5 + (319 / 250000 : ℝ) * (e z) ^ 3 * (d z) ^ 4 + (-341 / 1000000 : ℝ) * (e z) ^ 4 * (d z) ^ 3 + (87 / 1000000 : ℝ) * (e z) ^ 5 * (d z) ^ 2 + (-11 / 500000 : ℝ) * (e z) ^ 6 * (d z) ^ 1 + (3 / 500000 : ℝ) * (e z) ^ 7 * (d z) ^ 0 := by
  rw [a_10]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem bv_10_10 (z : ℝ) : B48 z 10 10 = (2 * 0 * (4859 / 250000 : ℝ)) * (e z) ^ 0 * (d z) ^ 8 + (2 * 1 * (1243 / 125000 : ℝ)) * (e z) ^ 0 * (d z) ^ 7 + (2 * 2 * (-2141 / 500000 : ℝ)) * (e z) ^ 1 * (d z) ^ 6 + (2 * 3 * (319 / 250000 : ℝ)) * (e z) ^ 2 * (d z) ^ 5 + (2 * 4 * (-341 / 1000000 : ℝ)) * (e z) ^ 3 * (d z) ^ 4 + (2 * 5 * (87 / 1000000 : ℝ)) * (e z) ^ 4 * (d z) ^ 3 + (2 * 6 * (-11 / 500000 : ℝ)) * (e z) ^ 5 * (d z) ^ 2 + (2 * 7 * (3 / 500000 : ℝ)) * (e z) ^ 6 * (d z) ^ 1 := by
  rw [bp_10]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem aa_10_10 (z : ℝ) : (A48 z * A48 z) 10 10 =
    (A48 z 10 1) ^ 2 + (A48 z 10 5) ^ 2 + (A48 z 10 10) ^ 2 + (A48 z 10 15) ^ 2 + (A48 z 10 20) ^ 2 + (A48 z 10 26) ^ 2 + (A48 z 10 28) ^ 2 + (A48 z 10 35) ^ 2 + (A48 z 10 36) ^ 2 + (A48 z 10 43) ^ 2 := by
  rw [Matrix.mul_apply, sum48]
  have hc (l : Fin 48) : A48 z l 10 = A48 z 10 l := A_symm z l 10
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
  simp only [hc, hz0, hz2, hz3, hz4, hz6, hz7, hz8, hz9, hz11, hz12, hz13, hz14, hz16, hz17, hz18, hz19, hz21, hz22, hz23, hz24, hz25, hz27, hz29, hz30, hz31, hz32, hz33, hz34, hz37, hz38, hz39, hz40, hz41, hz42, hz44, hz45, hz46, hz47, zero_mul, mul_zero, zero_add, add_zero]
  ring

theorem la_10_10 (z : ℝ) : (Λ * A48 z + A48 z * Λ) 10 10 =
    3 * A48 z 10 10 - A48 z 10 20 - A48 z 10 35 - A48 z 10 43 := by
  simp only [Matrix.add_apply, Matrix.mul_apply]
  rw [sum48, sum48]
  have hc (l : Fin 48) : A48 z l 10 = A48 z 10 l := A_symm z l 10
  have hl (l : Fin 48) : Λ l 10 = Λ 10 l := lambda_symm l 10
  simp only [hc, hl, lam_10]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem Q_sum_local (z : ℝ) (i j : Fin 48) : Q z i j = (if i.val ∈ ([0, 9, 14, 16, 27, 37, 41, 42] : List ℕ) ∧ j.val ∈ ([0, 9, 14, 16, 27, 37, 41, 42] : List ℕ) then B557.pev (B557.pget B557.P_g0 (([0, 9, 14, 16, 27, 37, 41, 42] : List ℕ).idxOf i.val) (([0, 9, 14, 16, 27, 37, 41, 42] : List ℕ).idxOf j.val)) z / (9677875000000000 : ℝ) else 0) + (if i.val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) ∧ j.val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pev (B557.pget B557.P_g1 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf i.val) (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf j.val)) z / (9677875000000000 : ℝ) else 0) + (if i.val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) ∧ j.val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pev (B557.pget B557.P_g2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf i.val) (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf j.val)) z / (9677875000000000 : ℝ) else 0) + (if i.val ∈ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ) ∧ j.val ∈ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ) then B557.pev (B557.pget B557.P_g3 (([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ).idxOf i.val) (([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ).idxOf j.val)) z / (9677875000000000 : ℝ) else 0) + (if i.val ∈ ([6, 45] : List ℕ) ∧ j.val ∈ ([6, 45] : List ℕ) then B557.pev (B557.pget B557.P_g4 (([6, 45] : List ℕ).idxOf i.val) (([6, 45] : List ℕ).idxOf j.val)) z / (557 : ℝ) else 0) + (if i.val ∈ ([7, 23, 32, 46] : List ℕ) ∧ j.val ∈ ([7, 23, 32, 46] : List ℕ) then B557.pev (B557.pget B557.P_g5 (([7, 23, 32, 46] : List ℕ).idxOf i.val) (([7, 23, 32, 46] : List ℕ).idxOf j.val)) z / (557 : ℝ) else 0) + (if i.val ∈ ([8, 22, 31, 47] : List ℕ) ∧ j.val ∈ ([8, 22, 31, 47] : List ℕ) then B557.pev (B557.pget B557.P_g6 (([8, 22, 31, 47] : List ℕ).idxOf i.val) (([8, 22, 31, 47] : List ℕ).idxOf j.val)) z / (557 : ℝ) else 0) + (if i.val ∈ ([21, 30] : List ℕ) ∧ j.val ∈ ([21, 30] : List ℕ) then B557.pev (B557.pget B557.P_g7 (([21, 30] : List ℕ).idxOf i.val) (([21, 30] : List ℕ).idxOf j.val)) z / (557 : ℝ) else 0) := by
  simp only [Q, Fin.sum_univ_eight]
  rfl

theorem q_10_10 (z : ℝ) : Q z 10 10 =
    B557.pev [195781500000000000, 0, 8586785494746000000, 101632088178000000, 152327192513266939158, 1907220578126640624, 1554256328621729398432, 14093935090992432912, 10582776675043428804996, 36156334311278267024, 52138562081045415069728, -188070874490463381392, 195360229129514348595934, -2230845896665139896000, 575273328649455414598784, -11168998726081914172608, 1361318807998585570593328, -36539360600856218429376, 2628324058225071566883328, -86069315660895104457024, 4181505796506502447353356, -151014633384574969194208, 5514196843400357069908032, -199715818005095997809952, 6045152198301114279709848, -199715818005095997809952, 5514196843400357069908032, -151014633384574969194208, 4181505796506502447353356, -86069315660895104457024, 2628324058225071566883328, -36539360600856218429376, 1361318807998585570593328, -11168998726081914172608, 575273328649455414598784, -2230845896665139896000, 195360229129514348595934, -188070874490463381392, 52138562081045415069728, 36156334311278267024, 10582776675043428804996, 14093935090992432912, 1554256328621729398432, 1907220578126640624, 152327192513266939158, 101632088178000000, 8586785494746000000, 0, 195781500000000000] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g1, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_10_10 (z : ℝ) : Q z 10 10 = Pclear z 10 10 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 10 10 =
      2 * (b z) ^ 4 + 8 * ((b z) ^ 2 * (2*z) ^ 2) + 16 * (2*z) ^ 4 := by
    change ZPN209.litN (2*z) (b z) 10 10 = _
    norm_num [N_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 10 10 = 3 := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = _
    norm_num [mode_square_rr, gg_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 10 10 = 3 / 2 := by norm_num [lam_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 10 = -1 := by
    change ((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 10).re = _
    rw [complex_extra]
    norm_num [show (G * L) 10 10 = -1 by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (10 : Fin 24)]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 10 10 = -1 := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change (L * L) 10 10 = _
    simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using LL_row_10 (10 : Fin 24)
  have hla : (Λ * A48 z) 10 10 + (A48 z * Λ) 10 10 =
      3 * A48 z 10 10 - A48 z 10 20 - A48 z 10 35 - A48 z 10 43 := la_10_10 z
  rw [q_10_10]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, aa_10_10, hla]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [av_10_1, av_10_5, av_10_10, av_10_15, av_10_20, av_10_26, av_10_28, av_10_35, av_10_36, av_10_43, bv_10_10]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

end CPhysUnit557Dense10Polynomial656
