import CPhysUnit557RawResidualExpansion240
import CPhysUnit557ConcreteCorrection239Values
import CPhysMeridianQuarticNormalForm237
import CPhysUnit557Rows08_09Core272
import CPhysUnit557Rows08_09Lambda272
import CPhysUnit557Rows08_09DenseCorrection272
import CPhysUnit557Rows08_09Q272
import Cert557
import Dense09Algebra280
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557DenseRow09ImagPolynomial280
open CPhysUnit557Rows08_09Clearing272

theorem LA_row (z : ℝ) (j : Fin (24+24)) :
    (Λ * A48 z) 33 j = A48 z 18 j + A48 z 33 j := by
  simp only [Matrix.mul_apply, lambda_row_33, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, one_mul]

theorem AL_row (z : ℝ) (j : Fin (24+24)) :
    (A48 z * Λ) 33 j =
      ad_33_3 (e z) (d z) * Λ 3 j + ad_33_13 (e z) (d z) * Λ 13 j +
      ad_33_17 (e z) (d z) * Λ 17 j + ad_33_18 (e z) (d z) * Λ 18 j +
      ad_33_24 (e z) (d z) * Λ 24 j + ad_33_33 (e z) (d z) * Λ 33 j +
      ad_33_38 (e z) (d z) * Λ 38 j + ad_33_40 (e z) (d z) * Λ 40 j := by
  simp only [Matrix.mul_apply, A_row_33, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem AA_row (z : ℝ) (j : Fin (24+24)) :
    (A48 z * A48 z) 33 j =
      ad_33_3 (e z) (d z) * A48 z 3 j + ad_33_13 (e z) (d z) * A48 z 13 j +
      ad_33_17 (e z) (d z) * A48 z 17 j + ad_33_18 (e z) (d z) * A48 z 18 j +
      ad_33_24 (e z) (d z) * A48 z 24 j + ad_33_33 (e z) (d z) * A48 z 33 j +
      ad_33_38 (e z) (d z) * A48 z 38 j + ad_33_40 (e z) (d z) * A48 z 40 j := by
  simp only [Matrix.mul_apply, A_row_33, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem rho_lift_left (M : Matrix (Fin 24) (Fin 24) ℝ) (q : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift M) 33 (Fin.castAdd 24 q) = 0 := by
  rw [show (33 : Fin (24+24)) = Fin.natAdd 24 (9 : Fin 24) from rfl]
  simp only [rho, Fin.addCases_right, Fin.addCases_left,
    CPhysOutputHermitianSymmetries134.lift, Complex.ofReal_im]
  change ((M 9 q : ℂ)).im = 0
  exact Complex.ofReal_im _

theorem rho_lift_right (M : Matrix (Fin 24) (Fin 24) ℝ) (q : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift M) 33 (Fin.natAdd 24 q) = M 9 q := by
  rw [show (33 : Fin (24+24)) = Fin.natAdd 24 (9 : Fin 24) from rfl]
  simp only [rho, Fin.addCases_right,
    CPhysOutputHermitianSymmetries134.lift, Complex.ofReal_re]
  change ((M 9 q : ℂ)).re = M 9 q
  exact Complex.ofReal_re _

theorem complex_W_row (q : Fin 24) :
    (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 9 q = 0 := by
  have hGL : (G * L) 9 q = 0 := GL_row_9 q
  have hL : L 9 q = 0 := L_row_9 q
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  change Complex.I * ((L 9 q : ℂ) - Complex.I *
    (CPhysOutputHermitianSymmetries134.lift G * CPhysOutputHermitianSymmetries134.lift L) 9 q) = 0
  rw [← CPhysOutputHermitianSymmetries134.lift_mul]
  change Complex.I * ((L 9 q : ℂ) - Complex.I * ((G * L) 9 q : ℂ)) = 0
  rw [hL, hGL]
  simp

theorem rho_W_zero (j : Fin (24+24)) :
    rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) 33 j = 0 := by
  rw [show (33 : Fin (24+24)) = Fin.natAdd 24 (9 : Fin 24) from rfl]
  refine Fin.addCases (fun q => ?_) (fun q => ?_) j <;>
    simp only [rho, Fin.addCases_right, Fin.addCases_left, complex_W_row,
      Complex.zero_im, Complex.zero_re]

theorem rho_LL_zero (j : Fin (24+24)) :
    rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 33 j = 0 := by
  rw [← CPhysOutputHermitianSymmetries134.lift_mul]
  refine Fin.addCases (fun q => ?_) (fun q => ?_) j
  · exact rho_lift_left _ q
  · rw [rho_lift_right]
    exact LL_row_9 q

end CPhysUnit557DenseRow09ImagPolynomial280

namespace CPhysUnit557DenseRow09ImagPolynomial280
open CPhysUnit557Rows08_09Clearing272
noncomputable def pc_3 (z : ℝ) : ℝ :=
  9 * (d z)^20 * (0) +
  (4 * α * z^2 * (k z)^2 * (d z)^18) * 0 +
  ((α/4-δ) * (k z)^2 * (d z)^20) * 0 +
  (4*z^2*(k z)^2*(d z)^9*(2*(d z)^2-16*z^2)) * ad_33_3 (e z) (d z) +
  (8*z^3*(b z)^2*(k z)^2*(d z)^8) * bd_3 (e z) (d z) -
  (16*z^4*(k z)^2*(d z)^9) * ((ad_18_3 (e z) (d z) + ad_33_3 (e z) (d z)) + (ad_33_3 (e z) (d z) * (1) + ad_33_13 (e z) (d z) * (0) + ad_33_17 (e z) (d z) * (0) + ad_33_18 (e z) (d z) * (0) + ad_33_24 (e z) (d z) * (0) + ad_33_33 (e z) (d z) * (0) + ad_33_38 (e z) (d z) * (0) + ad_33_40 (e z) (d z) * (0))) -
  (16*z^4*(b z)^2*(k z)^2/α) * (ad_33_3 (e z) (d z) * ad_3_3 (e z) (d z) + ad_33_13 (e z) (d z) * ad_13_3 (e z) (d z) + ad_33_17 (e z) (d z) * ad_17_3 (e z) (d z) + ad_33_18 (e z) (d z) * ad_18_3 (e z) (d z) + ad_33_24 (e z) (d z) * ad_24_3 (e z) (d z) + ad_33_33 (e z) (d z) * ad_33_3 (e z) (d z) + ad_33_38 (e z) (d z) * ad_38_3 (e z) (d z) + ad_33_40 (e z) (d z) * ad_40_3 (e z) (d z))

noncomputable def pc_13 (z : ℝ) : ℝ :=
  9 * (d z)^20 * (0) +
  (4 * α * z^2 * (k z)^2 * (d z)^18) * 0 +
  ((α/4-δ) * (k z)^2 * (d z)^20) * 0 +
  (4*z^2*(k z)^2*(d z)^9*(2*(d z)^2-16*z^2)) * ad_33_13 (e z) (d z) +
  (8*z^3*(b z)^2*(k z)^2*(d z)^8) * bd_13 (e z) (d z) -
  (16*z^4*(k z)^2*(d z)^9) * ((ad_18_13 (e z) (d z) + ad_33_13 (e z) (d z)) + (ad_33_3 (e z) (d z) * (0) + ad_33_13 (e z) (d z) * (1) + ad_33_17 (e z) (d z) * (0) + ad_33_18 (e z) (d z) * (0) + ad_33_24 (e z) (d z) * (0) + ad_33_33 (e z) (d z) * (0) + ad_33_38 (e z) (d z) * (-1) + ad_33_40 (e z) (d z) * (0))) -
  (16*z^4*(b z)^2*(k z)^2/α) * (ad_33_3 (e z) (d z) * ad_3_13 (e z) (d z) + ad_33_13 (e z) (d z) * ad_13_13 (e z) (d z) + ad_33_17 (e z) (d z) * ad_17_13 (e z) (d z) + ad_33_18 (e z) (d z) * ad_18_13 (e z) (d z) + ad_33_24 (e z) (d z) * ad_24_13 (e z) (d z) + ad_33_33 (e z) (d z) * ad_33_13 (e z) (d z) + ad_33_38 (e z) (d z) * ad_38_13 (e z) (d z) + ad_33_40 (e z) (d z) * ad_40_13 (e z) (d z))

noncomputable def pc_17 (z : ℝ) : ℝ :=
  9 * (d z)^20 * (0) +
  (4 * α * z^2 * (k z)^2 * (d z)^18) * 0 +
  ((α/4-δ) * (k z)^2 * (d z)^20) * 0 +
  (4*z^2*(k z)^2*(d z)^9*(2*(d z)^2-16*z^2)) * ad_33_17 (e z) (d z) +
  (8*z^3*(b z)^2*(k z)^2*(d z)^8) * bd_17 (e z) (d z) -
  (16*z^4*(k z)^2*(d z)^9) * ((ad_18_17 (e z) (d z) + ad_33_17 (e z) (d z)) + (ad_33_3 (e z) (d z) * (0) + ad_33_13 (e z) (d z) * (0) + ad_33_17 (e z) (d z) * (1) + ad_33_18 (e z) (d z) * (0) + ad_33_24 (e z) (d z) * (0) + ad_33_33 (e z) (d z) * (0) + ad_33_38 (e z) (d z) * (0) + ad_33_40 (e z) (d z) * (1))) -
  (16*z^4*(b z)^2*(k z)^2/α) * (ad_33_3 (e z) (d z) * ad_3_17 (e z) (d z) + ad_33_13 (e z) (d z) * ad_13_17 (e z) (d z) + ad_33_17 (e z) (d z) * ad_17_17 (e z) (d z) + ad_33_18 (e z) (d z) * ad_18_17 (e z) (d z) + ad_33_24 (e z) (d z) * ad_24_17 (e z) (d z) + ad_33_33 (e z) (d z) * ad_33_17 (e z) (d z) + ad_33_38 (e z) (d z) * ad_38_17 (e z) (d z) + ad_33_40 (e z) (d z) * ad_40_17 (e z) (d z))

noncomputable def pc_18 (z : ℝ) : ℝ :=
  9 * (d z)^20 * (0) +
  (4 * α * z^2 * (k z)^2 * (d z)^18) * 4 +
  ((α/4-δ) * (k z)^2 * (d z)^20) * 0 +
  (4*z^2*(k z)^2*(d z)^9*(2*(d z)^2-16*z^2)) * ad_33_18 (e z) (d z) +
  (8*z^3*(b z)^2*(k z)^2*(d z)^8) * bd_18 (e z) (d z) -
  (16*z^4*(k z)^2*(d z)^9) * ((ad_18_18 (e z) (d z) + ad_33_18 (e z) (d z)) + (ad_33_3 (e z) (d z) * (0) + ad_33_13 (e z) (d z) * (0) + ad_33_17 (e z) (d z) * (0) + ad_33_18 (e z) (d z) * (1) + ad_33_24 (e z) (d z) * (0) + ad_33_33 (e z) (d z) * (1) + ad_33_38 (e z) (d z) * (0) + ad_33_40 (e z) (d z) * (0))) -
  (16*z^4*(b z)^2*(k z)^2/α) * (ad_33_3 (e z) (d z) * ad_3_18 (e z) (d z) + ad_33_13 (e z) (d z) * ad_13_18 (e z) (d z) + ad_33_17 (e z) (d z) * ad_17_18 (e z) (d z) + ad_33_18 (e z) (d z) * ad_18_18 (e z) (d z) + ad_33_24 (e z) (d z) * ad_24_18 (e z) (d z) + ad_33_33 (e z) (d z) * ad_33_18 (e z) (d z) + ad_33_38 (e z) (d z) * ad_38_18 (e z) (d z) + ad_33_40 (e z) (d z) * ad_40_18 (e z) (d z))

noncomputable def pc_24 (z : ℝ) : ℝ :=
  9 * (d z)^20 * (0) +
  (4 * α * z^2 * (k z)^2 * (d z)^18) * 0 +
  ((α/4-δ) * (k z)^2 * (d z)^20) * 0 +
  (4*z^2*(k z)^2*(d z)^9*(2*(d z)^2-16*z^2)) * ad_33_24 (e z) (d z) +
  (8*z^3*(b z)^2*(k z)^2*(d z)^8) * bd_24 (e z) (d z) -
  (16*z^4*(k z)^2*(d z)^9) * ((ad_18_24 (e z) (d z) + ad_33_24 (e z) (d z)) + (ad_33_3 (e z) (d z) * (0) + ad_33_13 (e z) (d z) * (0) + ad_33_17 (e z) (d z) * (0) + ad_33_18 (e z) (d z) * (0) + ad_33_24 (e z) (d z) * (1) + ad_33_33 (e z) (d z) * (0) + ad_33_38 (e z) (d z) * (0) + ad_33_40 (e z) (d z) * (0))) -
  (16*z^4*(b z)^2*(k z)^2/α) * (ad_33_3 (e z) (d z) * ad_3_24 (e z) (d z) + ad_33_13 (e z) (d z) * ad_13_24 (e z) (d z) + ad_33_17 (e z) (d z) * ad_17_24 (e z) (d z) + ad_33_18 (e z) (d z) * ad_18_24 (e z) (d z) + ad_33_24 (e z) (d z) * ad_24_24 (e z) (d z) + ad_33_33 (e z) (d z) * ad_33_24 (e z) (d z) + ad_33_38 (e z) (d z) * ad_38_24 (e z) (d z) + ad_33_40 (e z) (d z) * ad_40_24 (e z) (d z))

noncomputable def pc_33 (z : ℝ) : ℝ :=
  9 * (d z)^20 * (2 * (b z)^4) +
  (4 * α * z^2 * (k z)^2 * (d z)^18) * 5 +
  ((α/4-δ) * (k z)^2 * (d z)^20) * 1 +
  (4*z^2*(k z)^2*(d z)^9*(2*(d z)^2-16*z^2)) * ad_33_33 (e z) (d z) +
  (8*z^3*(b z)^2*(k z)^2*(d z)^8) * bd_33 (e z) (d z) -
  (16*z^4*(k z)^2*(d z)^9) * ((ad_18_33 (e z) (d z) + ad_33_33 (e z) (d z)) + (ad_33_3 (e z) (d z) * (0) + ad_33_13 (e z) (d z) * (0) + ad_33_17 (e z) (d z) * (0) + ad_33_18 (e z) (d z) * (1) + ad_33_24 (e z) (d z) * (0) + ad_33_33 (e z) (d z) * (1) + ad_33_38 (e z) (d z) * (0) + ad_33_40 (e z) (d z) * (0))) -
  (16*z^4*(b z)^2*(k z)^2/α) * (ad_33_3 (e z) (d z) * ad_3_33 (e z) (d z) + ad_33_13 (e z) (d z) * ad_13_33 (e z) (d z) + ad_33_17 (e z) (d z) * ad_17_33 (e z) (d z) + ad_33_18 (e z) (d z) * ad_18_33 (e z) (d z) + ad_33_24 (e z) (d z) * ad_24_33 (e z) (d z) + ad_33_33 (e z) (d z) * ad_33_33 (e z) (d z) + ad_33_38 (e z) (d z) * ad_38_33 (e z) (d z) + ad_33_40 (e z) (d z) * ad_40_33 (e z) (d z))

noncomputable def pc_38 (z : ℝ) : ℝ :=
  9 * (d z)^20 * ((2 * (b z)^4 + 32 * (b z)^2 * z^2)) +
  (4 * α * z^2 * (k z)^2 * (d z)^18) * 0 +
  ((α/4-δ) * (k z)^2 * (d z)^20) * 0 +
  (4*z^2*(k z)^2*(d z)^9*(2*(d z)^2-16*z^2)) * ad_33_38 (e z) (d z) +
  (8*z^3*(b z)^2*(k z)^2*(d z)^8) * bd_38 (e z) (d z) -
  (16*z^4*(k z)^2*(d z)^9) * ((ad_18_38 (e z) (d z) + ad_33_38 (e z) (d z)) + (ad_33_3 (e z) (d z) * (0) + ad_33_13 (e z) (d z) * (-1) + ad_33_17 (e z) (d z) * (0) + ad_33_18 (e z) (d z) * (0) + ad_33_24 (e z) (d z) * (0) + ad_33_33 (e z) (d z) * (0) + ad_33_38 (e z) (d z) * (1) + ad_33_40 (e z) (d z) * (0))) -
  (16*z^4*(b z)^2*(k z)^2/α) * (ad_33_3 (e z) (d z) * ad_3_38 (e z) (d z) + ad_33_13 (e z) (d z) * ad_13_38 (e z) (d z) + ad_33_17 (e z) (d z) * ad_17_38 (e z) (d z) + ad_33_18 (e z) (d z) * ad_18_38 (e z) (d z) + ad_33_24 (e z) (d z) * ad_24_38 (e z) (d z) + ad_33_33 (e z) (d z) * ad_33_38 (e z) (d z) + ad_33_38 (e z) (d z) * ad_38_38 (e z) (d z) + ad_33_40 (e z) (d z) * ad_40_38 (e z) (d z))

noncomputable def pc_40 (z : ℝ) : ℝ :=
  9 * (d z)^20 * (-(2 * (b z)^4 + 32 * (b z)^2 * z^2)) +
  (4 * α * z^2 * (k z)^2 * (d z)^18) * 0 +
  ((α/4-δ) * (k z)^2 * (d z)^20) * 0 +
  (4*z^2*(k z)^2*(d z)^9*(2*(d z)^2-16*z^2)) * ad_33_40 (e z) (d z) +
  (8*z^3*(b z)^2*(k z)^2*(d z)^8) * bd_40 (e z) (d z) -
  (16*z^4*(k z)^2*(d z)^9) * ((ad_18_40 (e z) (d z) + ad_33_40 (e z) (d z)) + (ad_33_3 (e z) (d z) * (0) + ad_33_13 (e z) (d z) * (0) + ad_33_17 (e z) (d z) * (1) + ad_33_18 (e z) (d z) * (0) + ad_33_24 (e z) (d z) * (0) + ad_33_33 (e z) (d z) * (0) + ad_33_38 (e z) (d z) * (0) + ad_33_40 (e z) (d z) * (1))) -
  (16*z^4*(b z)^2*(k z)^2/α) * (ad_33_3 (e z) (d z) * ad_3_40 (e z) (d z) + ad_33_13 (e z) (d z) * ad_13_40 (e z) (d z) + ad_33_17 (e z) (d z) * ad_17_40 (e z) (d z) + ad_33_18 (e z) (d z) * ad_18_40 (e z) (d z) + ad_33_24 (e z) (d z) * ad_24_40 (e z) (d z) + ad_33_33 (e z) (d z) * ad_33_40 (e z) (d z) + ad_33_38 (e z) (d z) * ad_38_40 (e z) (d z) + ad_33_40 (e z) (d z) * ad_40_40 (e z) (d z))

end CPhysUnit557DenseRow09ImagPolynomial280

namespace CPhysUnit557DenseRow09ImagPolynomial280
open CPhysUnit557Rows08_09Clearing272

theorem av_3_3 (z : ℝ) : A48 z 3 3 = ad_3_3 (e z) (d z) := by
  rw [A_row_3]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_3_3 : Λ 3 3 = (1 : ℝ) := by
  rw [lambda_row_3]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_3_13 (z : ℝ) : A48 z 3 13 = ad_3_13 (e z) (d z) := by
  rw [A_row_3]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_3_13 : Λ 3 13 = (0 : ℝ) := by
  rw [lambda_row_3]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_3_17 (z : ℝ) : A48 z 3 17 = ad_3_17 (e z) (d z) := by
  rw [A_row_3]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_3_17 : Λ 3 17 = (0 : ℝ) := by
  rw [lambda_row_3]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_3_18 (z : ℝ) : A48 z 3 18 = ad_3_18 (e z) (d z) := by
  rw [A_row_3]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_3_18 : Λ 3 18 = (0 : ℝ) := by
  rw [lambda_row_3]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_3_24 (z : ℝ) : A48 z 3 24 = ad_3_24 (e z) (d z) := by
  rw [A_row_3]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_3_24 : Λ 3 24 = (0 : ℝ) := by
  rw [lambda_row_3]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_3_33 (z : ℝ) : A48 z 3 33 = ad_3_33 (e z) (d z) := by
  rw [A_row_3]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_3_33 : Λ 3 33 = (0 : ℝ) := by
  rw [lambda_row_3]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_3_38 (z : ℝ) : A48 z 3 38 = ad_3_38 (e z) (d z) := by
  rw [A_row_3]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_3_38 : Λ 3 38 = (0 : ℝ) := by
  rw [lambda_row_3]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_3_40 (z : ℝ) : A48 z 3 40 = ad_3_40 (e z) (d z) := by
  rw [A_row_3]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_3_40 : Λ 3 40 = (0 : ℝ) := by
  rw [lambda_row_3]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_13_3 (z : ℝ) : A48 z 13 3 = ad_13_3 (e z) (d z) := by
  rw [A_row_13]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_13_3 : Λ 13 3 = (0 : ℝ) := by
  rw [lambda_row_13]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_13_13 (z : ℝ) : A48 z 13 13 = ad_13_13 (e z) (d z) := by
  rw [A_row_13]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_13_13 : Λ 13 13 = (1 : ℝ) := by
  rw [lambda_row_13]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_13_17 (z : ℝ) : A48 z 13 17 = ad_13_17 (e z) (d z) := by
  rw [A_row_13]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_13_17 : Λ 13 17 = (0 : ℝ) := by
  rw [lambda_row_13]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_13_18 (z : ℝ) : A48 z 13 18 = ad_13_18 (e z) (d z) := by
  rw [A_row_13]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_13_18 : Λ 13 18 = (0 : ℝ) := by
  rw [lambda_row_13]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_13_24 (z : ℝ) : A48 z 13 24 = ad_13_24 (e z) (d z) := by
  rw [A_row_13]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_13_24 : Λ 13 24 = (0 : ℝ) := by
  rw [lambda_row_13]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_13_33 (z : ℝ) : A48 z 13 33 = ad_13_33 (e z) (d z) := by
  rw [A_row_13]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_13_33 : Λ 13 33 = (0 : ℝ) := by
  rw [lambda_row_13]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_13_38 (z : ℝ) : A48 z 13 38 = ad_13_38 (e z) (d z) := by
  rw [A_row_13]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_13_38 : Λ 13 38 = (-1 : ℝ) := by
  rw [lambda_row_13]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_13_40 (z : ℝ) : A48 z 13 40 = ad_13_40 (e z) (d z) := by
  rw [A_row_13]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_13_40 : Λ 13 40 = (0 : ℝ) := by
  rw [lambda_row_13]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_17_3 (z : ℝ) : A48 z 17 3 = ad_17_3 (e z) (d z) := by
  rw [A_row_17]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_17_3 : Λ 17 3 = (0 : ℝ) := by
  rw [lambda_row_17]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_17_13 (z : ℝ) : A48 z 17 13 = ad_17_13 (e z) (d z) := by
  rw [A_row_17]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_17_13 : Λ 17 13 = (0 : ℝ) := by
  rw [lambda_row_17]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_17_17 (z : ℝ) : A48 z 17 17 = ad_17_17 (e z) (d z) := by
  rw [A_row_17]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_17_17 : Λ 17 17 = (1 : ℝ) := by
  rw [lambda_row_17]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_17_18 (z : ℝ) : A48 z 17 18 = ad_17_18 (e z) (d z) := by
  rw [A_row_17]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_17_18 : Λ 17 18 = (0 : ℝ) := by
  rw [lambda_row_17]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_17_24 (z : ℝ) : A48 z 17 24 = ad_17_24 (e z) (d z) := by
  rw [A_row_17]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_17_24 : Λ 17 24 = (0 : ℝ) := by
  rw [lambda_row_17]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_17_33 (z : ℝ) : A48 z 17 33 = ad_17_33 (e z) (d z) := by
  rw [A_row_17]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_17_33 : Λ 17 33 = (0 : ℝ) := by
  rw [lambda_row_17]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_17_38 (z : ℝ) : A48 z 17 38 = ad_17_38 (e z) (d z) := by
  rw [A_row_17]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_17_38 : Λ 17 38 = (0 : ℝ) := by
  rw [lambda_row_17]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_17_40 (z : ℝ) : A48 z 17 40 = ad_17_40 (e z) (d z) := by
  rw [A_row_17]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_17_40 : Λ 17 40 = (1 : ℝ) := by
  rw [lambda_row_17]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_18_3 (z : ℝ) : A48 z 18 3 = ad_18_3 (e z) (d z) := by
  rw [A_row_18]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_18_3 : Λ 18 3 = (0 : ℝ) := by
  rw [lambda_row_18]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_18_13 (z : ℝ) : A48 z 18 13 = ad_18_13 (e z) (d z) := by
  rw [A_row_18]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_18_13 : Λ 18 13 = (0 : ℝ) := by
  rw [lambda_row_18]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_18_17 (z : ℝ) : A48 z 18 17 = ad_18_17 (e z) (d z) := by
  rw [A_row_18]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_18_17 : Λ 18 17 = (0 : ℝ) := by
  rw [lambda_row_18]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_18_18 (z : ℝ) : A48 z 18 18 = ad_18_18 (e z) (d z) := by
  rw [A_row_18]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_18_18 : Λ 18 18 = (1 : ℝ) := by
  rw [lambda_row_18]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_18_24 (z : ℝ) : A48 z 18 24 = ad_18_24 (e z) (d z) := by
  rw [A_row_18]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_18_24 : Λ 18 24 = (0 : ℝ) := by
  rw [lambda_row_18]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_18_33 (z : ℝ) : A48 z 18 33 = ad_18_33 (e z) (d z) := by
  rw [A_row_18]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_18_33 : Λ 18 33 = (1 : ℝ) := by
  rw [lambda_row_18]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_18_38 (z : ℝ) : A48 z 18 38 = ad_18_38 (e z) (d z) := by
  rw [A_row_18]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_18_38 : Λ 18 38 = (0 : ℝ) := by
  rw [lambda_row_18]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_18_40 (z : ℝ) : A48 z 18 40 = ad_18_40 (e z) (d z) := by
  rw [A_row_18]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_18_40 : Λ 18 40 = (0 : ℝ) := by
  rw [lambda_row_18]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_24_3 (z : ℝ) : A48 z 24 3 = ad_24_3 (e z) (d z) := by
  rw [A_row_24]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_24_3 : Λ 24 3 = (0 : ℝ) := by
  rw [lambda_row_24]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_24_13 (z : ℝ) : A48 z 24 13 = ad_24_13 (e z) (d z) := by
  rw [A_row_24]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_24_13 : Λ 24 13 = (0 : ℝ) := by
  rw [lambda_row_24]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_24_17 (z : ℝ) : A48 z 24 17 = ad_24_17 (e z) (d z) := by
  rw [A_row_24]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_24_17 : Λ 24 17 = (0 : ℝ) := by
  rw [lambda_row_24]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_24_18 (z : ℝ) : A48 z 24 18 = ad_24_18 (e z) (d z) := by
  rw [A_row_24]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_24_18 : Λ 24 18 = (0 : ℝ) := by
  rw [lambda_row_24]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_24_24 (z : ℝ) : A48 z 24 24 = ad_24_24 (e z) (d z) := by
  rw [A_row_24]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_24_24 : Λ 24 24 = (1 : ℝ) := by
  rw [lambda_row_24]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_24_33 (z : ℝ) : A48 z 24 33 = ad_24_33 (e z) (d z) := by
  rw [A_row_24]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_24_33 : Λ 24 33 = (0 : ℝ) := by
  rw [lambda_row_24]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_24_38 (z : ℝ) : A48 z 24 38 = ad_24_38 (e z) (d z) := by
  rw [A_row_24]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_24_38 : Λ 24 38 = (0 : ℝ) := by
  rw [lambda_row_24]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_24_40 (z : ℝ) : A48 z 24 40 = ad_24_40 (e z) (d z) := by
  rw [A_row_24]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_24_40 : Λ 24 40 = (0 : ℝ) := by
  rw [lambda_row_24]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_33_3 (z : ℝ) : A48 z 33 3 = ad_33_3 (e z) (d z) := by
  rw [A_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_33_3 : Λ 33 3 = (0 : ℝ) := by
  rw [lambda_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_33_13 (z : ℝ) : A48 z 33 13 = ad_33_13 (e z) (d z) := by
  rw [A_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_33_13 : Λ 33 13 = (0 : ℝ) := by
  rw [lambda_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_33_17 (z : ℝ) : A48 z 33 17 = ad_33_17 (e z) (d z) := by
  rw [A_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_33_17 : Λ 33 17 = (0 : ℝ) := by
  rw [lambda_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_33_18 (z : ℝ) : A48 z 33 18 = ad_33_18 (e z) (d z) := by
  rw [A_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_33_18 : Λ 33 18 = (1 : ℝ) := by
  rw [lambda_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_33_24 (z : ℝ) : A48 z 33 24 = ad_33_24 (e z) (d z) := by
  rw [A_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_33_24 : Λ 33 24 = (0 : ℝ) := by
  rw [lambda_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_33_33 (z : ℝ) : A48 z 33 33 = ad_33_33 (e z) (d z) := by
  rw [A_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_33_33 : Λ 33 33 = (1 : ℝ) := by
  rw [lambda_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_33_38 (z : ℝ) : A48 z 33 38 = ad_33_38 (e z) (d z) := by
  rw [A_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_33_38 : Λ 33 38 = (0 : ℝ) := by
  rw [lambda_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_33_40 (z : ℝ) : A48 z 33 40 = ad_33_40 (e z) (d z) := by
  rw [A_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_33_40 : Λ 33 40 = (0 : ℝ) := by
  rw [lambda_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_38_3 (z : ℝ) : A48 z 38 3 = ad_38_3 (e z) (d z) := by
  rw [A_row_38]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_38_3 : Λ 38 3 = (0 : ℝ) := by
  rw [lambda_row_38]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_38_13 (z : ℝ) : A48 z 38 13 = ad_38_13 (e z) (d z) := by
  rw [A_row_38]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_38_13 : Λ 38 13 = (-1 : ℝ) := by
  rw [lambda_row_38]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_38_17 (z : ℝ) : A48 z 38 17 = ad_38_17 (e z) (d z) := by
  rw [A_row_38]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_38_17 : Λ 38 17 = (0 : ℝ) := by
  rw [lambda_row_38]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_38_18 (z : ℝ) : A48 z 38 18 = ad_38_18 (e z) (d z) := by
  rw [A_row_38]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_38_18 : Λ 38 18 = (0 : ℝ) := by
  rw [lambda_row_38]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_38_24 (z : ℝ) : A48 z 38 24 = ad_38_24 (e z) (d z) := by
  rw [A_row_38]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_38_24 : Λ 38 24 = (0 : ℝ) := by
  rw [lambda_row_38]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_38_33 (z : ℝ) : A48 z 38 33 = ad_38_33 (e z) (d z) := by
  rw [A_row_38]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_38_33 : Λ 38 33 = (0 : ℝ) := by
  rw [lambda_row_38]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_38_38 (z : ℝ) : A48 z 38 38 = ad_38_38 (e z) (d z) := by
  rw [A_row_38]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_38_38 : Λ 38 38 = (1 : ℝ) := by
  rw [lambda_row_38]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_38_40 (z : ℝ) : A48 z 38 40 = ad_38_40 (e z) (d z) := by
  rw [A_row_38]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_38_40 : Λ 38 40 = (0 : ℝ) := by
  rw [lambda_row_38]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_40_3 (z : ℝ) : A48 z 40 3 = ad_40_3 (e z) (d z) := by
  rw [A_row_40]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_40_3 : Λ 40 3 = (0 : ℝ) := by
  rw [lambda_row_40]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_40_13 (z : ℝ) : A48 z 40 13 = ad_40_13 (e z) (d z) := by
  rw [A_row_40]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_40_13 : Λ 40 13 = (0 : ℝ) := by
  rw [lambda_row_40]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_40_17 (z : ℝ) : A48 z 40 17 = ad_40_17 (e z) (d z) := by
  rw [A_row_40]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_40_17 : Λ 40 17 = (1 : ℝ) := by
  rw [lambda_row_40]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_40_18 (z : ℝ) : A48 z 40 18 = ad_40_18 (e z) (d z) := by
  rw [A_row_40]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_40_18 : Λ 40 18 = (0 : ℝ) := by
  rw [lambda_row_40]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_40_24 (z : ℝ) : A48 z 40 24 = ad_40_24 (e z) (d z) := by
  rw [A_row_40]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_40_24 : Λ 40 24 = (0 : ℝ) := by
  rw [lambda_row_40]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_40_33 (z : ℝ) : A48 z 40 33 = ad_40_33 (e z) (d z) := by
  rw [A_row_40]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_40_33 : Λ 40 33 = (0 : ℝ) := by
  rw [lambda_row_40]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_40_38 (z : ℝ) : A48 z 40 38 = ad_40_38 (e z) (d z) := by
  rw [A_row_40]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_40_38 : Λ 40 38 = (0 : ℝ) := by
  rw [lambda_row_40]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem av_40_40 (z : ℝ) : A48 z 40 40 = ad_40_40 (e z) (d z) := by
  rw [A_row_40]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]

theorem lv_40_40 : Λ 40 40 = (1 : ℝ) := by
  rw [lambda_row_40]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem bv_3 (z : ℝ) : B48 z 33 3 = bd_3 (e z) (d z) := by
  rw [B_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem nv_3 (z : ℝ) :
    rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 33 3 = 0 := by
  exact rho_lift_left _ (3 : Fin 24)

theorem bv_13 (z : ℝ) : B48 z 33 13 = bd_13 (e z) (d z) := by
  rw [B_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem nv_13 (z : ℝ) :
    rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 33 13 = 0 := by
  exact rho_lift_left _ (13 : Fin 24)

theorem bv_17 (z : ℝ) : B48 z 33 17 = bd_17 (e z) (d z) := by
  rw [B_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem nv_17 (z : ℝ) :
    rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 33 17 = 0 := by
  exact rho_lift_left _ (17 : Fin 24)

theorem bv_18 (z : ℝ) : B48 z 33 18 = bd_18 (e z) (d z) := by
  rw [B_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem nv_18 (z : ℝ) :
    rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 33 18 = 0 := by
  exact rho_lift_left _ (18 : Fin 24)

theorem bv_24 (z : ℝ) : B48 z 33 24 = bd_24 (e z) (d z) := by
  rw [B_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem nv_24 (z : ℝ) :
    rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 33 24 = 0 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 33 (Fin.natAdd 24 (0 : Fin 24)) = _
  rw [rho_lift_right, N_row_9]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
  <;> ring

theorem bv_33 (z : ℝ) : B48 z 33 33 = bd_33 (e z) (d z) := by
  rw [B_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem nv_33 (z : ℝ) :
    rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 33 33 = 2 * (b z)^4 := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 33 (Fin.natAdd 24 (9 : Fin 24)) = _
  rw [rho_lift_right, N_row_9]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
  <;> ring

theorem bv_38 (z : ℝ) : B48 z 33 38 = bd_38 (e z) (d z) := by
  rw [B_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem nv_38 (z : ℝ) :
    rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 33 38 = (2 * (b z)^4 + 32 * (b z)^2 * z^2) := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 33 (Fin.natAdd 24 (14 : Fin 24)) = _
  rw [rho_lift_right, N_row_9]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
  <;> ring

theorem bv_40 (z : ℝ) : B48 z 33 40 = bd_40 (e z) (d z) := by
  rw [B_row_33]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
theorem nv_40 (z : ℝ) :
    rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 33 40 = -(2 * (b z)^4 + 32 * (b z)^2 * z^2) := by
  change rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 33 (Fin.natAdd 24 (16 : Fin 24)) = _
  rw [rho_lift_right, N_row_9]
  norm_num only [Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
  <;> ring

theorem P_entry_3 (z : ℝ) : Pclear z 33 3 = pc_3 z := by
  unfold Pclear
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nv_3, mode_square_row_33, LA_row, AL_row, AA_row, rho_W_zero, rho_LL_zero,
    av_3_3, av_13_3, av_17_3, av_18_3, av_24_3, av_33_3, av_38_3, av_40_3, lv_3_3, lv_13_3, lv_17_3, lv_18_3, lv_24_3, lv_33_3, lv_38_3, lv_40_3, bv_3]
  norm_num only [pc_3, Matrix.one_apply, Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
  <;> ring


theorem P_entry_13 (z : ℝ) : Pclear z 33 13 = pc_13 z := by
  unfold Pclear
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nv_13, mode_square_row_33, LA_row, AL_row, AA_row, rho_W_zero, rho_LL_zero,
    av_3_13, av_13_13, av_17_13, av_18_13, av_24_13, av_33_13, av_38_13, av_40_13, lv_3_13, lv_13_13, lv_17_13, lv_18_13, lv_24_13, lv_33_13, lv_38_13, lv_40_13, bv_13]
  norm_num only [pc_13, Matrix.one_apply, Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
  <;> ring


theorem P_entry_17 (z : ℝ) : Pclear z 33 17 = pc_17 z := by
  unfold Pclear
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nv_17, mode_square_row_33, LA_row, AL_row, AA_row, rho_W_zero, rho_LL_zero,
    av_3_17, av_13_17, av_17_17, av_18_17, av_24_17, av_33_17, av_38_17, av_40_17, lv_3_17, lv_13_17, lv_17_17, lv_18_17, lv_24_17, lv_33_17, lv_38_17, lv_40_17, bv_17]
  norm_num only [pc_17, Matrix.one_apply, Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
  <;> ring


theorem P_entry_18 (z : ℝ) : Pclear z 33 18 = pc_18 z := by
  unfold Pclear
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nv_18, mode_square_row_33, LA_row, AL_row, AA_row, rho_W_zero, rho_LL_zero,
    av_3_18, av_13_18, av_17_18, av_18_18, av_24_18, av_33_18, av_38_18, av_40_18, lv_3_18, lv_13_18, lv_17_18, lv_18_18, lv_24_18, lv_33_18, lv_38_18, lv_40_18, bv_18]
  norm_num only [pc_18, Matrix.one_apply, Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
  <;> ring


theorem P_entry_24 (z : ℝ) : Pclear z 33 24 = pc_24 z := by
  unfold Pclear
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nv_24, mode_square_row_33, LA_row, AL_row, AA_row, rho_W_zero, rho_LL_zero,
    av_3_24, av_13_24, av_17_24, av_18_24, av_24_24, av_33_24, av_38_24, av_40_24, lv_3_24, lv_13_24, lv_17_24, lv_18_24, lv_24_24, lv_33_24, lv_38_24, lv_40_24, bv_24]
  norm_num only [pc_24, Matrix.one_apply, Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
  <;> ring


theorem P_entry_33 (z : ℝ) : Pclear z 33 33 = pc_33 z := by
  unfold Pclear
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nv_33, mode_square_row_33, LA_row, AL_row, AA_row, rho_W_zero, rho_LL_zero,
    av_3_33, av_13_33, av_17_33, av_18_33, av_24_33, av_33_33, av_38_33, av_40_33, lv_3_33, lv_13_33, lv_17_33, lv_18_33, lv_24_33, lv_33_33, lv_38_33, lv_40_33, bv_33]
  norm_num only [pc_33, Matrix.one_apply, Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
  <;> ring


theorem P_entry_38 (z : ℝ) : Pclear z 33 38 = pc_38 z := by
  unfold Pclear
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nv_38, mode_square_row_33, LA_row, AL_row, AA_row, rho_W_zero, rho_LL_zero,
    av_3_38, av_13_38, av_17_38, av_18_38, av_24_38, av_33_38, av_38_38, av_40_38, lv_3_38, lv_13_38, lv_17_38, lv_18_38, lv_24_38, lv_33_38, lv_38_38, lv_40_38, bv_38]
  norm_num only [pc_38, Matrix.one_apply, Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
  <;> ring


theorem P_entry_40 (z : ℝ) : Pclear z 33 40 = pc_40 z := by
  unfold Pclear
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    nv_40, mode_square_row_33, LA_row, AL_row, AA_row, rho_W_zero, rho_LL_zero,
    av_3_40, av_13_40, av_17_40, av_18_40, av_24_40, av_33_40, av_38_40, av_40_40, lv_3_40, lv_13_40, lv_17_40, lv_18_40, lv_24_40, lv_33_40, lv_38_40, lv_40_40, bv_40]
  norm_num only [pc_40, Matrix.one_apply, Fin.ext_iff, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47, val24_0, val24_1, val24_2, val24_3, val24_4, val24_5, val24_6, val24_7, val24_8, val24_9, val24_10, val24_11, val24_12, val24_13, val24_14, val24_15, val24_16, val24_17, val24_18, val24_19, val24_20, val24_21, val24_22, val24_23, ite_true, ite_false, add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
  <;> ring

end CPhysUnit557DenseRow09ImagPolynomial280

namespace CPhysUnit557DenseRow09ImagPolynomial280
open CPhysUnit557Rows08_09Clearing272
theorem scalar_3 (z : ℝ) : B557.pev [0, 0, 288345704670000000, -2369304065610000000, 18969970319093256324, -135349351258015513008, 901803834523562481136, -5813307258463686291216, 29974029680523132644152, -126918638186180762321808, 427308919408830517455472, -1150126594523122601845040, 2341725058863832568262708, -3037383523265247051174720, -411252546538165994088384, 15908778441175802242871744, -54114710470079451148106592, 120930469278418831382988480, -202680967513013569520822080, 256239175637078130215834432, -218168980498971439720699064, 46607381495166228010512736, 228910528366735403355577120, -492790434329685284525061600, 602353196639106901400078416, -492790434329685284525061600, 228910528366735403355577120, 46607381495166228010512736, -218168980498971439720699064, 256239175637078130215834432, -202680967513013569520822080, 120930469278418831382988480, -54114710470079451148106592, 15908778441175802242871744, -411252546538165994088384, -3037383523265247051174720, 2341725058863832568262708, -1150126594523122601845040, 427308919408830517455472, -126918638186180762321808, 29974029680523132644152, -5813307258463686291216, 901803834523562481136, -135349351258015513008, 18969970319093256324, -2369304065610000000, 288345704670000000, 0, 0] z / (9677875000000000 : ℝ) = pc_3 z := by
  simp only [pc_3, bd_3, ad_33_3, ad_33_13, ad_33_17, ad_33_18, ad_33_24, ad_33_33, ad_33_38, ad_33_40, ad_3_3, ad_13_3, ad_17_3, ad_18_3, ad_24_3, ad_38_3, ad_40_3, e, d, b, k, α, δ, B557.pev]
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one, List.foldr_cons, List.foldr_nil]
  ring


theorem scalar_13 (z : ℝ) : B557.pev [0, 0, -1097065483326000000, 19797528580074000000, -177059787417096069096, 1402761000709760431608, -9936240391600292065824, 62769108022916042992968, -346273751357716509527600, 1648136006306391244361992, -6765838207713718217303840, 24036083750312160987557944, -74267813227924338654953928, 200228709971965847558266080, -471814862633669453327677952, 970239691344126771835490464, -1731649618748134280953536064, 2648274890815417717783241504, -3376997551579952929358955904, 3360446151901210148680536800, -2057677769944677269763470928, -653739958976932356603243632, 4151611868380977297597916224, -7156105570314713375171635728, 8345507851084407948443289824, -7156105570314713375171635728, 4151611868380977297597916224, -653739958976932356603243632, -2057677769944677269763470928, 3360446151901210148680536800, -3376997551579952929358955904, 2648274890815417717783241504, -1731649618748134280953536064, 970239691344126771835490464, -471814862633669453327677952, 200228709971965847558266080, -74267813227924338654953928, 24036083750312160987557944, -6765838207713718217303840, 1648136006306391244361992, -346273751357716509527600, 62769108022916042992968, -9936240391600292065824, 1402761000709760431608, -177059787417096069096, 19797528580074000000, -1097065483326000000, 0, 0] z / (9677875000000000 : ℝ) = pc_13 z := by
  simp only [pc_13, bd_13, ad_33_3, ad_33_13, ad_33_17, ad_33_18, ad_33_24, ad_33_33, ad_33_38, ad_33_40, ad_3_13, ad_13_13, ad_17_13, ad_18_13, ad_24_13, ad_38_13, ad_40_13, e, d, b, k, α, δ, B557.pev]
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one, List.foldr_cons, List.foldr_nil]
  ring


theorem scalar_17 (z : ℝ) : B557.pev [0, 0, -1097065483326000000, 19797528580074000000, -177059787417096069096, 1402761000709760431608, -9936240391600292065824, 62769108022916042992968, -346273751357716509527600, 1648136006306391244361992, -6765838207713718217303840, 24036083750312160987557944, -74267813227924338654953928, 200228709971965847558266080, -471814862633669453327677952, 970239691344126771835490464, -1731649618748134280953536064, 2648274890815417717783241504, -3376997551579952929358955904, 3360446151901210148680536800, -2057677769944677269763470928, -653739958976932356603243632, 4151611868380977297597916224, -7156105570314713375171635728, 8345507851084407948443289824, -7156105570314713375171635728, 4151611868380977297597916224, -653739958976932356603243632, -2057677769944677269763470928, 3360446151901210148680536800, -3376997551579952929358955904, 2648274890815417717783241504, -1731649618748134280953536064, 970239691344126771835490464, -471814862633669453327677952, 200228709971965847558266080, -74267813227924338654953928, 24036083750312160987557944, -6765838207713718217303840, 1648136006306391244361992, -346273751357716509527600, 62769108022916042992968, -9936240391600292065824, 1402761000709760431608, -177059787417096069096, 19797528580074000000, -1097065483326000000, 0, 0] z / (9677875000000000 : ℝ) = pc_17 z := by
  simp only [pc_17, bd_17, ad_33_3, ad_33_13, ad_33_17, ad_33_18, ad_33_24, ad_33_33, ad_33_38, ad_33_40, ad_3_17, ad_13_17, ad_17_17, ad_18_17, ad_24_17, ad_38_17, ad_40_17, e, d, b, k, α, δ, B557.pev]
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one, List.foldr_cons, List.foldr_nil]
  ring


theorem scalar_18 (z : ℝ) : B557.pev [0, 0, 3376959689475000000, -38385088038612000000, 375605257252180116693, -2711880283020155755776, 19727431203019444743896, -123762791567617705951104, 691969318436410734740334, -3300551828590849682752896, 13619853417471297281760088, -48499914292805474902695680, 150444108116446351157347313, -407133277556466912889305856, 964249788787018622736428128, -1993908865231322714794372096, 3582723957376008588404224552, -5521247440310846384159883264, 7110558947025781400795667744, -7180944021733352478946533376, 4575504358827538563157779514, 1014443590048868308001829888, -8311983615028090173781891696, 14628334263852206319591420160, -17134932180702435462179833132, 14628334263852206319591420160, -8311983615028090173781891696, 1014443590048868308001829888, 4575504358827538563157779514, -7180944021733352478946533376, 7110558947025781400795667744, -5521247440310846384159883264, 3582723957376008588404224552, -1993908865231322714794372096, 964249788787018622736428128, -407133277556466912889305856, 150444108116446351157347313, -48499914292805474902695680, 13619853417471297281760088, -3300551828590849682752896, 691969318436410734740334, -123762791567617705951104, 19727431203019444743896, -2711880283020155755776, 375605257252180116693, -38385088038612000000, 3376959689475000000, 0, 0] z / (9677875000000000 : ℝ) = pc_18 z := by
  simp only [pc_18, bd_18, ad_33_3, ad_33_13, ad_33_17, ad_33_18, ad_33_24, ad_33_33, ad_33_38, ad_33_40, ad_3_18, ad_13_18, ad_17_18, ad_18_18, ad_24_18, ad_38_18, ad_40_18, e, d, b, k, α, δ, B557.pev]
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one, List.foldr_cons, List.foldr_nil]
  ring


theorem scalar_24 (z : ℝ) : B557.pev [0, 0, 288345704670000000, -2369304065610000000, 18969970319093256324, -135349351258015513008, 901803834523562481136, -5813307258463686291216, 29974029680523132644152, -126918638186180762321808, 427308919408830517455472, -1150126594523122601845040, 2341725058863832568262708, -3037383523265247051174720, -411252546538165994088384, 15908778441175802242871744, -54114710470079451148106592, 120930469278418831382988480, -202680967513013569520822080, 256239175637078130215834432, -218168980498971439720699064, 46607381495166228010512736, 228910528366735403355577120, -492790434329685284525061600, 602353196639106901400078416, -492790434329685284525061600, 228910528366735403355577120, 46607381495166228010512736, -218168980498971439720699064, 256239175637078130215834432, -202680967513013569520822080, 120930469278418831382988480, -54114710470079451148106592, 15908778441175802242871744, -411252546538165994088384, -3037383523265247051174720, 2341725058863832568262708, -1150126594523122601845040, 427308919408830517455472, -126918638186180762321808, 29974029680523132644152, -5813307258463686291216, 901803834523562481136, -135349351258015513008, 18969970319093256324, -2369304065610000000, 288345704670000000, 0, 0] z / (9677875000000000 : ℝ) = pc_24 z := by
  simp only [pc_24, bd_24, ad_33_3, ad_33_13, ad_33_17, ad_33_18, ad_33_24, ad_33_33, ad_33_38, ad_33_40, ad_3_24, ad_13_24, ad_17_24, ad_18_24, ad_24_24, ad_38_24, ad_40_24, e, d, b, k, α, δ, B557.pev]
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one, List.foldr_cons, List.foldr_nil]
  ring


theorem scalar_33 (z : ℝ) : B557.pev [195781500000000000, 0, 3115730310525000000, 38385088038612000000, -270930751252180116693, 2711880283020155755776, -18687760965019444743896, 123762791567617705951104, -684903395633410734740334, 3300551828590849682752896, -13584821551881297281760088, 48499914292805474902695680, -150311845043068351157347313, 407133277556466912889305856, -963857935237264622736428128, 1993908865231322714794372096, -3581793307937222088404224552, 5521247440310846384159883264, -7108759943338273400795667744, 7180944021733352478946533376, -4572643589446462563157779514, -1014443590048868308001829888, 8315752336667014173781891696, -14628334263852206319591420160, 17139061789139181462179833132, -14628334263852206319591420160, 8315752336667014173781891696, -1014443590048868308001829888, -4572643589446462563157779514, 7180944021733352478946533376, -7108759943338273400795667744, 5521247440310846384159883264, -3581793307937222088404224552, 1993908865231322714794372096, -963857935237264622736428128, 407133277556466912889305856, -150311845043068351157347313, 48499914292805474902695680, -13584821551881297281760088, 3300551828590849682752896, -684903395633410734740334, 123762791567617705951104, -18687760965019444743896, 2711880283020155755776, -270930751252180116693, 38385088038612000000, 3115730310525000000, 0, 195781500000000000] z / (9677875000000000 : ℝ) = pc_33 z := by
  simp only [pc_33, bd_33, ad_33_3, ad_33_13, ad_33_17, ad_33_18, ad_33_24, ad_33_33, ad_33_38, ad_33_40, ad_3_33, ad_13_33, ad_17_33, ad_18_33, ad_24_33, ad_38_33, ad_40_33, e, d, b, k, α, δ, B557.pev]
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one, List.foldr_cons, List.foldr_nil]
  ring


theorem scalar_38 (z : ℝ) : B557.pev [174201750000000000, 0, 6671521483326000000, -19797528580074000000, 247437294417096069096, -1402761000709760431608, 10443515887600292065824, -62769108022916042992968, 348682264753216509527600, -1648136006306391244361992, 6773904445545718217303840, -24036083750312160987557944, 74287447158763338654953928, -200228709971965847558266080, 471849496728797453327677952, -970239691344126771835490464, 1731691312717584530953536064, -2648274890815417717783241504, 3377022759269984929358955904, -3360446151901210148680536800, 2057659314314475269763470928, 653739958976932356603243632, -4151680289253921297597916224, 7156105570314713375171635728, -8345598553754790948443289824, 7156105570314713375171635728, -4151680289253921297597916224, 653739958976932356603243632, 2057659314314475269763470928, -3360446151901210148680536800, 3377022759269984929358955904, -2648274890815417717783241504, 1731691312717584530953536064, -970239691344126771835490464, 471849496728797453327677952, -200228709971965847558266080, 74287447158763338654953928, -24036083750312160987557944, 6773904445545718217303840, -1648136006306391244361992, 348682264753216509527600, -62769108022916042992968, 10443515887600292065824, -1402761000709760431608, 247437294417096069096, -19797528580074000000, 6671521483326000000, 0, 174201750000000000] z / (9677875000000000 : ℝ) = pc_38 z := by
  simp only [pc_38, bd_38, ad_33_3, ad_33_13, ad_33_17, ad_33_18, ad_33_24, ad_33_33, ad_33_38, ad_33_40, ad_3_38, ad_13_38, ad_17_38, ad_18_38, ad_24_38, ad_38_38, ad_40_38, e, d, b, k, α, δ, B557.pev]
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one, List.foldr_cons, List.foldr_nil]
  ring


theorem scalar_40 (z : ℝ) : B557.pev [-174201750000000000, 0, -6671521483326000000, 19797528580074000000, -247437294417096069096, 1402761000709760431608, -10443515887600292065824, 62769108022916042992968, -348682264753216509527600, 1648136006306391244361992, -6773904445545718217303840, 24036083750312160987557944, -74287447158763338654953928, 200228709971965847558266080, -471849496728797453327677952, 970239691344126771835490464, -1731691312717584530953536064, 2648274890815417717783241504, -3377022759269984929358955904, 3360446151901210148680536800, -2057659314314475269763470928, -653739958976932356603243632, 4151680289253921297597916224, -7156105570314713375171635728, 8345598553754790948443289824, -7156105570314713375171635728, 4151680289253921297597916224, -653739958976932356603243632, -2057659314314475269763470928, 3360446151901210148680536800, -3377022759269984929358955904, 2648274890815417717783241504, -1731691312717584530953536064, 970239691344126771835490464, -471849496728797453327677952, 200228709971965847558266080, -74287447158763338654953928, 24036083750312160987557944, -6773904445545718217303840, 1648136006306391244361992, -348682264753216509527600, 62769108022916042992968, -10443515887600292065824, 1402761000709760431608, -247437294417096069096, 19797528580074000000, -6671521483326000000, 0, -174201750000000000] z / (9677875000000000 : ℝ) = pc_40 z := by
  simp only [pc_40, bd_40, ad_33_3, ad_33_13, ad_33_17, ad_33_18, ad_33_24, ad_33_33, ad_33_38, ad_33_40, ad_3_40, ad_13_40, ad_17_40, ad_18_40, ad_24_40, ad_38_40, ad_40_40, e, d, b, k, α, δ, B557.pev]
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one, List.foldr_cons, List.foldr_nil]
  ring


end CPhysUnit557DenseRow09ImagPolynomial280

namespace CPhysUnit557DenseRow09ImagPolynomial280

theorem entry_3 (z : ℝ) : CPhysUnit557Rows08_09Clearing272.Q z 33 3 = Pclear z 33 3 := by
  rw [CPhysUnit557Rows08_09Clearing272.Q_33_3, P_entry_3]
  exact scalar_3 z

theorem entry_13 (z : ℝ) : CPhysUnit557Rows08_09Clearing272.Q z 33 13 = Pclear z 33 13 := by
  rw [CPhysUnit557Rows08_09Clearing272.Q_33_13, P_entry_13]
  exact scalar_13 z

theorem entry_17 (z : ℝ) : CPhysUnit557Rows08_09Clearing272.Q z 33 17 = Pclear z 33 17 := by
  rw [CPhysUnit557Rows08_09Clearing272.Q_33_17, P_entry_17]
  exact scalar_17 z

theorem entry_18 (z : ℝ) : CPhysUnit557Rows08_09Clearing272.Q z 33 18 = Pclear z 33 18 := by
  rw [CPhysUnit557Rows08_09Clearing272.Q_33_18, P_entry_18]
  exact scalar_18 z

theorem entry_24 (z : ℝ) : CPhysUnit557Rows08_09Clearing272.Q z 33 24 = Pclear z 33 24 := by
  rw [CPhysUnit557Rows08_09Clearing272.Q_33_24, P_entry_24]
  exact scalar_24 z

theorem entry_33 (z : ℝ) : CPhysUnit557Rows08_09Clearing272.Q z 33 33 = Pclear z 33 33 := by
  rw [CPhysUnit557Rows08_09Clearing272.Q_33_33, P_entry_33]
  exact scalar_33 z

theorem entry_38 (z : ℝ) : CPhysUnit557Rows08_09Clearing272.Q z 33 38 = Pclear z 33 38 := by
  rw [CPhysUnit557Rows08_09Clearing272.Q_33_38, P_entry_38]
  exact scalar_38 z

theorem entry_40 (z : ℝ) : CPhysUnit557Rows08_09Clearing272.Q z 33 40 = Pclear z 33 40 := by
  rw [CPhysUnit557Rows08_09Clearing272.Q_33_40, P_entry_40]
  exact scalar_40 z

theorem row33_group_unique (g : Fin 8)
    (hg : (33 : ℕ) ∈ CPhysUnit557Rows08_09Clearing272.cidx g) : g = 3 := by
  fin_cases g <;> norm_num [CPhysUnit557Rows08_09Clearing272.cidx,
    Fin.ext_iff, CPhysUnit557Rows08_09Clearing272.val8_3] at hg ⊢

set_option maxHeartbeats 800000 in
theorem same_group_row (z : ℝ) (i j : Fin (24+24)) (hi : i.val = 33)
    (hs : ∃ g : Fin 8, i.val ∈ CPhysUnit557Rows08_09Clearing272.cidx g ∧
      j.val ∈ CPhysUnit557Rows08_09Clearing272.cidx g) :
    CPhysUnit557Rows08_09Clearing272.Q z i j = Pclear z i j := by
  have hi' : i = 33 := Fin.ext hi
  subst i
  rcases hs with ⟨g,hg,hj⟩
  have hg3 : g = 3 := row33_group_unique g (by
    simpa only [CPhysUnit557Rows08_09Clearing272.val48_33] using hg)
  subst g
  change j.val ∈ ([3,13,17,18,24,33,38,40] : List ℕ) at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with h3 | h13 | h17 | h18 | h24 | h33 | h38 | h40
  · have hj' : j = (3 : Fin (24+24)) := Fin.ext h3
    subst j
    exact entry_3 z
  · have hj' : j = (13 : Fin (24+24)) := Fin.ext h13
    subst j
    exact entry_13 z
  · have hj' : j = (17 : Fin (24+24)) := Fin.ext h17
    subst j
    exact entry_17 z
  · have hj' : j = (18 : Fin (24+24)) := Fin.ext h18
    subst j
    exact entry_18 z
  · have hj' : j = (24 : Fin (24+24)) := Fin.ext h24
    subst j
    exact entry_24 z
  · have hj' : j = (33 : Fin (24+24)) := Fin.ext h33
    subst j
    exact entry_33 z
  · have hj' : j = (38 : Fin (24+24)) := Fin.ext h38
    subst j
    exact entry_38 z
  · have hj' : j = (40 : Fin (24+24)) := Fin.ext h40
    subst j
    exact entry_40 z

set_option maxHeartbeats 800000 in
theorem literal_unit557_dense_row_09_imaginary
    (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 33) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let raw : Fin 8 → List (List (List ℚ)) := ![[
      [
        [(-25061/1000000), (27071/250000), (-22527/200000), (22527/200000), (25061/1000000), (-22527/200000), (-22527/200000), (27071/250000)],
        [(27071/250000), (134731/500000), (-25911/1000000), (25911/1000000), (-27071/250000), (-25911/1000000), (-25911/1000000), (134731/500000)],
        [(-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000), (22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000)],
        [(22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000), (-22527/200000), (9411/1000000), (9411/1000000), (25911/1000000)],
        [(25061/1000000), (-27071/250000), (22527/200000), (-22527/200000), (-25061/1000000), (22527/200000), (22527/200000), (-27071/250000)],
        [(-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000), (22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000)],
        [(-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000), (22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000)],
        [(27071/250000), (134731/500000), (-25911/1000000), (25911/1000000), (-27071/250000), (-25911/1000000), (-25911/1000000), (134731/500000)]
      ],
      [
        [(59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500), (-59509/1000000), (4213/62500), (4213/62500), (-214281/1000000)],
        [(-214281/1000000), (486087/1000000), (-48017/200000), (48017/200000), (214281/1000000), (-48017/200000), (-48017/200000), (486087/1000000)],
        [(4213/62500), (-48017/200000), (26939/200000), (-26939/200000), (-4213/62500), (26939/200000), (26939/200000), (-48017/200000)],
        [(-4213/62500), (48017/200000), (-26939/200000), (26939/200000), (4213/62500), (-26939/200000), (-26939/200000), (48017/200000)],
        [(-59509/1000000), (214281/1000000), (-4213/62500), (4213/62500), (59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000)],
        [(4213/62500), (-48017/200000), (26939/200000), (-26939/200000), (-4213/62500), (26939/200000), (26939/200000), (-48017/200000)],
        [(4213/62500), (-48017/200000), (26939/200000), (-26939/200000), (-4213/62500), (26939/200000), (26939/200000), (-48017/200000)],
        [(-214281/1000000), (486087/1000000), (-48017/200000), (48017/200000), (214281/1000000), (-48017/200000), (-48017/200000), (486087/1000000)]
      ],
      [
        [(26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000), (-26619/1000000), (5047/500000), (5047/500000), (-33713/1000000)],
        [(-33713/1000000), (-431311/500000), (58747/125000), (-58747/125000), (33713/1000000), (58747/125000), (58747/125000), (-431311/500000)],
        [(5047/500000), (58747/125000), (-246317/1000000), (246317/1000000), (-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000)],
        [(-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000), (5047/500000), (246317/1000000), (246317/1000000), (-58747/125000)],
        [(-26619/1000000), (33713/1000000), (-5047/500000), (5047/500000), (26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000)],
        [(5047/500000), (58747/125000), (-246317/1000000), (246317/1000000), (-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000)],
        [(5047/500000), (58747/125000), (-246317/1000000), (246317/1000000), (-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000)],
        [(-33713/1000000), (-431311/500000), (58747/125000), (-58747/125000), (33713/1000000), (58747/125000), (58747/125000), (-431311/500000)]
      ],
      [
        [(12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000), (-12507/1000000), (44533/1000000), (44533/1000000), (-59857/1000000)],
        [(-59857/1000000), (792249/1000000), (-79573/200000), (79573/200000), (59857/1000000), (-79573/200000), (-79573/200000), (792249/1000000)],
        [(44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000), (-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000)],
        [(-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000), (44533/1000000), (-205049/1000000), (-205049/1000000), (79573/200000)],
        [(-12507/1000000), (59857/1000000), (-44533/1000000), (44533/1000000), (12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000)],
        [(44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000), (-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000)],
        [(44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000), (-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000)],
        [(-59857/1000000), (792249/1000000), (-79573/200000), (79573/200000), (59857/1000000), (-79573/200000), (-79573/200000), (792249/1000000)]
      ],
      [
        [(-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000), (1167/250000), (-16459/1000000), (-16459/1000000), (72843/1000000)],
        [(72843/1000000), (-112287/200000), (138297/500000), (-138297/500000), (-72843/1000000), (138297/500000), (138297/500000), (-112287/200000)],
        [(-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000), (16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000)],
        [(16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000), (-16459/1000000), (130493/1000000), (130493/1000000), (-138297/500000)],
        [(1167/250000), (-72843/1000000), (16459/1000000), (-16459/1000000), (-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000)],
        [(-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000), (16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000)],
        [(-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000), (16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000)],
        [(72843/1000000), (-112287/200000), (138297/500000), (-138297/500000), (-72843/1000000), (138297/500000), (138297/500000), (-112287/200000)]
      ],
      [
        [(-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000), (3943/1000000), (5393/1000000), (5393/1000000), (2577/100000)],
        [(2577/100000), (1419/6250), (-97863/1000000), (97863/1000000), (-2577/100000), (-97863/1000000), (-97863/1000000), (1419/6250)],
        [(5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000), (-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000)],
        [(-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000), (5393/1000000), (-5019/125000), (-5019/125000), (97863/1000000)],
        [(3943/1000000), (-2577/100000), (-5393/1000000), (5393/1000000), (-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000)],
        [(5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000), (-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000)],
        [(5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000), (-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000)],
        [(2577/100000), (1419/6250), (-97863/1000000), (97863/1000000), (-2577/100000), (-97863/1000000), (-97863/1000000), (1419/6250)]
      ],
      [
        [(-98/15625), (48439/1000000), (-863/125000), (863/125000), (98/15625), (-863/125000), (-863/125000), (48439/1000000)],
        [(48439/1000000), (-11751/100000), (932/15625), (-932/15625), (-48439/1000000), (932/15625), (932/15625), (-11751/100000)],
        [(-863/125000), (932/15625), (-45601/1000000), (45601/1000000), (863/125000), (-45601/1000000), (-45601/1000000), (932/15625)],
        [(863/125000), (-932/15625), (45601/1000000), (-45601/1000000), (-863/125000), (45601/1000000), (45601/1000000), (-932/15625)],
        [(98/15625), (-48439/1000000), (863/125000), (-863/125000), (-98/15625), (863/125000), (863/125000), (-48439/1000000)],
        [(-863/125000), (932/15625), (-45601/1000000), (45601/1000000), (863/125000), (-45601/1000000), (-45601/1000000), (932/15625)],
        [(-863/125000), (932/15625), (-45601/1000000), (45601/1000000), (863/125000), (-45601/1000000), (-45601/1000000), (932/15625)],
        [(48439/1000000), (-11751/100000), (932/15625), (-932/15625), (-48439/1000000), (932/15625), (932/15625), (-11751/100000)]
      ],
      [
        [(-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000), (1241/250000), (1451/1000000), (1451/1000000), (30411/1000000)],
        [(30411/1000000), (18111/250000), (-29149/500000), (29149/500000), (-30411/1000000), (-29149/500000), (-29149/500000), (18111/250000)],
        [(1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000), (-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000)],
        [(-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000), (1451/1000000), (-5313/1000000), (-5313/1000000), (29149/500000)],
        [(1241/250000), (-30411/1000000), (-1451/1000000), (1451/1000000), (-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000)],
        [(1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000), (-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000)],
        [(1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000), (-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000)],
        [(30411/1000000), (18111/250000), (-29149/500000), (29149/500000), (-30411/1000000), (-29149/500000), (-29149/500000), (18111/250000)]
      ]
    ],
    [
      [
        [(3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000), (3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000)],
        [(3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000), (3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000)],
        [(-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000)],
        [(8809/500000), (8809/500000), (-20653/500000), (5487/62500), (20653/500000), (8809/500000), (-8809/500000), (-20653/500000), (-5487/62500), (-20653/500000)],
        [(4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000), (4141/500000), (-4141/500000), (-4859/250000), (-20653/500000), (-4859/250000)],
        [(3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000), (3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000)],
        [(-3493/1000000), (-3493/1000000), (4141/500000), (-8809/500000), (-4141/500000), (-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000)],
        [(-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000)],
        [(-8809/500000), (-8809/500000), (20653/500000), (-5487/62500), (-20653/500000), (-8809/500000), (8809/500000), (20653/500000), (5487/62500), (20653/500000)],
        [(-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000)]
      ],
      [
        [(19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000)],
        [(7391/1000000), (7391/1000000), (-21171/1000000), (1803/40000), (21171/1000000), (7391/1000000), (-7391/1000000), (-21171/1000000), (-1803/40000), (-21171/1000000)],
        [(3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (-3469/1000000), (-1243/125000), (-21171/1000000), (-1243/125000)],
        [(19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(-19/15625), (-19/15625), (3469/1000000), (-7391/1000000), (-3469/1000000), (-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000)],
        [(-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000)],
        [(-7391/1000000), (-7391/1000000), (21171/1000000), (-1803/40000), (-21171/1000000), (-7391/1000000), (7391/1000000), (21171/1000000), (1803/40000), (21171/1000000)],
        [(-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000)]
      ],
      [
        [(-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000)],
        [(-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000)],
        [(303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000), (303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000)],
        [(-3223/1000000), (-3223/1000000), (9099/1000000), (-19337/1000000), (-9099/1000000), (-3223/1000000), (3223/1000000), (9099/1000000), (19337/1000000), (9099/1000000)],
        [(-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (303/200000), (2141/500000), (9099/1000000), (2141/500000)],
        [(-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000)],
        [(541/1000000), (541/1000000), (-303/200000), (3223/1000000), (303/200000), (541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000)],
        [(303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000), (303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000)],
        [(3223/1000000), (3223/1000000), (-9099/1000000), (19337/1000000), (9099/1000000), (3223/1000000), (-3223/1000000), (-9099/1000000), (-19337/1000000), (-9099/1000000)],
        [(303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000), (303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000)]
      ],
      [
        [(79/500000), (79/500000), (-7/15625), (19/20000), (7/15625), (79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625)],
        [(79/500000), (79/500000), (-7/15625), (19/20000), (7/15625), (79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625)],
        [(-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000), (-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000)],
        [(19/20000), (19/20000), (-2707/1000000), (359/62500), (2707/1000000), (19/20000), (-19/20000), (-2707/1000000), (-359/62500), (-2707/1000000)],
        [(7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000), (7/15625), (-7/15625), (-319/250000), (-2707/1000000), (-319/250000)],
        [(79/500000), (79/500000), (-7/15625), (19/20000), (7/15625), (79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625)],
        [(-79/500000), (-79/500000), (7/15625), (-19/20000), (-7/15625), (-79/500000), (79/500000), (7/15625), (19/20000), (7/15625)],
        [(-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000), (-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000)],
        [(-19/20000), (-19/20000), (2707/1000000), (-359/62500), (-2707/1000000), (-19/20000), (19/20000), (2707/1000000), (359/62500), (2707/1000000)],
        [(-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000), (-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000)]
      ],
      [
        [(-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000), (-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000)],
        [(-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000), (-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000)],
        [(59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000), (59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000)],
        [(-1/4000), (-1/4000), (361/500000), (-1529/1000000), (-361/500000), (-1/4000), (1/4000), (361/500000), (1529/1000000), (361/500000)],
        [(-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000), (-59/500000), (59/500000), (341/1000000), (361/500000), (341/1000000)],
        [(-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000), (-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000)],
        [(41/1000000), (41/1000000), (-59/500000), (1/4000), (59/500000), (41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000)],
        [(59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000), (59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000)],
        [(1/4000), (1/4000), (-361/500000), (1529/1000000), (361/500000), (1/4000), (-1/4000), (-361/500000), (-1529/1000000), (-361/500000)],
        [(59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000), (59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000)]
      ],
      [
        [(1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000), (1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000)],
        [(1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000), (1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000)],
        [(-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000), (-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000)],
        [(63/1000000), (63/1000000), (-37/200000), (39/100000), (37/200000), (63/1000000), (-63/1000000), (-37/200000), (-39/100000), (-37/200000)],
        [(3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000), (3/100000), (-3/100000), (-87/1000000), (-37/200000), (-87/1000000)],
        [(1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000), (1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000)],
        [(-1/100000), (-1/100000), (3/100000), (-63/1000000), (-3/100000), (-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000)],
        [(-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000), (-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000)],
        [(-63/1000000), (-63/1000000), (37/200000), (-39/100000), (-37/200000), (-63/1000000), (63/1000000), (37/200000), (39/100000), (37/200000)],
        [(-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000), (-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000)]
      ],
      [
        [(-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000)],
        [(-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000)],
        [(7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000), (7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000)],
        [(-1/62500), (-1/62500), (23/500000), (-49/500000), (-23/500000), (-1/62500), (1/62500), (23/500000), (49/500000), (23/500000)],
        [(-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000), (-7/1000000), (7/1000000), (11/500000), (23/500000), (11/500000)],
        [(-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000)],
        [(3/1000000), (3/1000000), (-7/1000000), (1/62500), (7/1000000), (3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000)],
        [(7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000), (7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000)],
        [(1/62500), (1/62500), (-23/500000), (49/500000), (23/500000), (1/62500), (-1/62500), (-23/500000), (-49/500000), (-23/500000)],
        [(7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000), (7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000)]
      ],
      [
        [(1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000), (1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000)],
        [(1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000), (1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000)],
        [(-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000), (-1/500000), (1/500000), (3/500000), (3/250000), (3/500000)],
        [(1/250000), (1/250000), (-3/250000), (3/125000), (3/250000), (1/250000), (-1/250000), (-3/250000), (-3/125000), (-3/250000)],
        [(1/500000), (1/500000), (-3/500000), (3/250000), (3/500000), (1/500000), (-1/500000), (-3/500000), (-3/250000), (-3/500000)],
        [(1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000), (1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000)],
        [(-1/1000000), (-1/1000000), (1/500000), (-1/250000), (-1/500000), (-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000)],
        [(-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000), (-1/500000), (1/500000), (3/500000), (3/250000), (3/500000)],
        [(-1/250000), (-1/250000), (3/250000), (-3/125000), (-3/250000), (-1/250000), (1/250000), (3/250000), (3/125000), (3/250000)],
        [(-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000), (-1/500000), (1/500000), (3/500000), (3/250000), (3/500000)]
      ]
    ],
    [
      [
        [(3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000), (-3493/1000000), (-3493/1000000), (4141/500000), (-8809/500000), (-4141/500000)],
        [(-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000), (3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000)],
        [(-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000), (4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000)],
        [(-8809/500000), (8809/500000), (20653/500000), (5487/62500), (20653/500000), (8809/500000), (8809/500000), (-20653/500000), (5487/62500), (20653/500000)],
        [(-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000), (4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000)],
        [(-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000), (3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000)],
        [(-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000), (3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000)],
        [(4141/500000), (-4141/500000), (-4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000)],
        [(-8809/500000), (8809/500000), (20653/500000), (5487/62500), (20653/500000), (8809/500000), (8809/500000), (-20653/500000), (5487/62500), (20653/500000)],
        [(-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000), (4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000)]
      ],
      [
        [(19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000), (-19/15625), (-19/15625), (3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000)],
        [(-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000)],
        [(-7391/1000000), (7391/1000000), (21171/1000000), (1803/40000), (21171/1000000), (7391/1000000), (7391/1000000), (-21171/1000000), (1803/40000), (21171/1000000)],
        [(-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000)],
        [(-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000)],
        [(-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000)],
        [(3469/1000000), (-3469/1000000), (-1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000)],
        [(-7391/1000000), (7391/1000000), (21171/1000000), (1803/40000), (21171/1000000), (7391/1000000), (7391/1000000), (-21171/1000000), (1803/40000), (21171/1000000)],
        [(-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000)]
      ],
      [
        [(-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000), (541/1000000), (541/1000000), (-303/200000), (3223/1000000), (303/200000)],
        [(541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000)],
        [(303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000)],
        [(3223/1000000), (-3223/1000000), (-9099/1000000), (-19337/1000000), (-9099/1000000), (-3223/1000000), (-3223/1000000), (9099/1000000), (-19337/1000000), (-9099/1000000)],
        [(303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000)],
        [(541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000)],
        [(541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000)],
        [(-303/200000), (303/200000), (2141/500000), (9099/1000000), (2141/500000), (303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000)],
        [(3223/1000000), (-3223/1000000), (-9099/1000000), (-19337/1000000), (-9099/1000000), (-3223/1000000), (-3223/1000000), (9099/1000000), (-19337/1000000), (-9099/1000000)],
        [(303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000)]
      ],
      [
        [(79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625), (-79/500000), (-79/500000), (7/15625), (-19/20000), (-7/15625)],
        [(-79/500000), (79/500000), (7/15625), (19/20000), (7/15625), (79/500000), (79/500000), (-7/15625), (19/20000), (7/15625)],
        [(-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000), (7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000)],
        [(-19/20000), (19/20000), (2707/1000000), (359/62500), (2707/1000000), (19/20000), (19/20000), (-2707/1000000), (359/62500), (2707/1000000)],
        [(-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000), (7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000)],
        [(-79/500000), (79/500000), (7/15625), (19/20000), (7/15625), (79/500000), (79/500000), (-7/15625), (19/20000), (7/15625)],
        [(-79/500000), (79/500000), (7/15625), (19/20000), (7/15625), (79/500000), (79/500000), (-7/15625), (19/20000), (7/15625)],
        [(7/15625), (-7/15625), (-319/250000), (-2707/1000000), (-319/250000), (-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000)],
        [(-19/20000), (19/20000), (2707/1000000), (359/62500), (2707/1000000), (19/20000), (19/20000), (-2707/1000000), (359/62500), (2707/1000000)],
        [(-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000), (7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000)]
      ],
      [
        [(-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000), (41/1000000), (41/1000000), (-59/500000), (1/4000), (59/500000)],
        [(41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000), (-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000)],
        [(59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000), (-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000)],
        [(1/4000), (-1/4000), (-361/500000), (-1529/1000000), (-361/500000), (-1/4000), (-1/4000), (361/500000), (-1529/1000000), (-361/500000)],
        [(59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000), (-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000)],
        [(41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000), (-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000)],
        [(41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000), (-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000)],
        [(-59/500000), (59/500000), (341/1000000), (361/500000), (341/1000000), (59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000)],
        [(1/4000), (-1/4000), (-361/500000), (-1529/1000000), (-361/500000), (-1/4000), (-1/4000), (361/500000), (-1529/1000000), (-361/500000)],
        [(59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000), (-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000)]
      ],
      [
        [(1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000), (-1/100000), (-1/100000), (3/100000), (-63/1000000), (-3/100000)],
        [(-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000), (1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000)],
        [(-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000), (3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000)],
        [(-63/1000000), (63/1000000), (37/200000), (39/100000), (37/200000), (63/1000000), (63/1000000), (-37/200000), (39/100000), (37/200000)],
        [(-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000), (3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000)],
        [(-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000), (1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000)],
        [(-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000), (1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000)],
        [(3/100000), (-3/100000), (-87/1000000), (-37/200000), (-87/1000000), (-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000)],
        [(-63/1000000), (63/1000000), (37/200000), (39/100000), (37/200000), (63/1000000), (63/1000000), (-37/200000), (39/100000), (37/200000)],
        [(-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000), (3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000)]
      ],
      [
        [(-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000), (3/1000000), (3/1000000), (-7/1000000), (1/62500), (7/1000000)],
        [(3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000)],
        [(7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000), (-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000)],
        [(1/62500), (-1/62500), (-23/500000), (-49/500000), (-23/500000), (-1/62500), (-1/62500), (23/500000), (-49/500000), (-23/500000)],
        [(7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000), (-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000)],
        [(3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000)],
        [(3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000)],
        [(-7/1000000), (7/1000000), (11/500000), (23/500000), (11/500000), (7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000)],
        [(1/62500), (-1/62500), (-23/500000), (-49/500000), (-23/500000), (-1/62500), (-1/62500), (23/500000), (-49/500000), (-23/500000)],
        [(7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000), (-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000)]
      ],
      [
        [(1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000), (-1/1000000), (-1/1000000), (1/500000), (-1/250000), (-1/500000)],
        [(-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000), (1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000)],
        [(-1/500000), (1/500000), (3/500000), (3/250000), (3/500000), (1/500000), (1/500000), (-3/500000), (3/250000), (3/500000)],
        [(-1/250000), (1/250000), (3/250000), (3/125000), (3/250000), (1/250000), (1/250000), (-3/250000), (3/125000), (3/250000)],
        [(-1/500000), (1/500000), (3/500000), (3/250000), (3/500000), (1/500000), (1/500000), (-3/500000), (3/250000), (3/500000)],
        [(-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000), (1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000)],
        [(-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000), (1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000)],
        [(1/500000), (-1/500000), (-3/500000), (-3/250000), (-3/500000), (-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000)],
        [(-1/250000), (1/250000), (3/250000), (3/125000), (3/250000), (1/250000), (1/250000), (-3/250000), (3/125000), (3/250000)],
        [(-1/500000), (1/500000), (3/500000), (3/250000), (3/500000), (1/500000), (1/500000), (-3/500000), (3/250000), (3/500000)]
      ]
    ],
    [
      [
        [(-25061/1000000), (22527/200000), (22527/200000), (-27071/250000), (-25061/1000000), (27071/250000), (-22527/200000), (22527/200000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)],
        [(-27071/250000), (-25911/1000000), (-25911/1000000), (134731/500000), (-27071/250000), (-134731/500000), (25911/1000000), (-25911/1000000)],
        [(-25061/1000000), (22527/200000), (22527/200000), (-27071/250000), (-25061/1000000), (27071/250000), (-22527/200000), (22527/200000)],
        [(27071/250000), (25911/1000000), (25911/1000000), (-134731/500000), (27071/250000), (134731/500000), (-25911/1000000), (25911/1000000)],
        [(-22527/200000), (9411/1000000), (9411/1000000), (25911/1000000), (-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)]
      ],
      [
        [(59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000), (59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)],
        [(214281/1000000), (-48017/200000), (-48017/200000), (486087/1000000), (214281/1000000), (-486087/1000000), (48017/200000), (-48017/200000)],
        [(59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000), (59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500)],
        [(-214281/1000000), (48017/200000), (48017/200000), (-486087/1000000), (-214281/1000000), (486087/1000000), (-48017/200000), (48017/200000)],
        [(4213/62500), (-26939/200000), (-26939/200000), (48017/200000), (4213/62500), (-48017/200000), (26939/200000), (-26939/200000)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)]
      ],
      [
        [(26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000), (26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)],
        [(33713/1000000), (58747/125000), (58747/125000), (-431311/500000), (33713/1000000), (431311/500000), (-58747/125000), (58747/125000)],
        [(26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000), (26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000)],
        [(-33713/1000000), (-58747/125000), (-58747/125000), (431311/500000), (-33713/1000000), (-431311/500000), (58747/125000), (-58747/125000)],
        [(5047/500000), (246317/1000000), (246317/1000000), (-58747/125000), (5047/500000), (58747/125000), (-246317/1000000), (246317/1000000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)]
      ],
      [
        [(12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000), (12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)],
        [(59857/1000000), (-79573/200000), (-79573/200000), (792249/1000000), (59857/1000000), (-792249/1000000), (79573/200000), (-79573/200000)],
        [(12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000), (12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000)],
        [(-59857/1000000), (79573/200000), (79573/200000), (-792249/1000000), (-59857/1000000), (792249/1000000), (-79573/200000), (79573/200000)],
        [(44533/1000000), (-205049/1000000), (-205049/1000000), (79573/200000), (44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)]
      ],
      [
        [(-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000), (-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)],
        [(-72843/1000000), (138297/500000), (138297/500000), (-112287/200000), (-72843/1000000), (112287/200000), (-138297/500000), (138297/500000)],
        [(-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000), (-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000)],
        [(72843/1000000), (-138297/500000), (-138297/500000), (112287/200000), (72843/1000000), (-112287/200000), (138297/500000), (-138297/500000)],
        [(-16459/1000000), (130493/1000000), (130493/1000000), (-138297/500000), (-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)]
      ],
      [
        [(-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000), (-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)],
        [(-2577/100000), (-97863/1000000), (-97863/1000000), (1419/6250), (-2577/100000), (-1419/6250), (97863/1000000), (-97863/1000000)],
        [(-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000), (-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000)],
        [(2577/100000), (97863/1000000), (97863/1000000), (-1419/6250), (2577/100000), (1419/6250), (-97863/1000000), (97863/1000000)],
        [(5393/1000000), (-5019/125000), (-5019/125000), (97863/1000000), (5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)]
      ],
      [
        [(-98/15625), (863/125000), (863/125000), (-48439/1000000), (-98/15625), (48439/1000000), (-863/125000), (863/125000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)],
        [(-48439/1000000), (932/15625), (932/15625), (-11751/100000), (-48439/1000000), (11751/100000), (-932/15625), (932/15625)],
        [(-98/15625), (863/125000), (863/125000), (-48439/1000000), (-98/15625), (48439/1000000), (-863/125000), (863/125000)],
        [(48439/1000000), (-932/15625), (-932/15625), (11751/100000), (48439/1000000), (-11751/100000), (932/15625), (-932/15625)],
        [(-863/125000), (45601/1000000), (45601/1000000), (-932/15625), (-863/125000), (932/15625), (-45601/1000000), (45601/1000000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)]
      ],
      [
        [(-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000), (-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)],
        [(-30411/1000000), (-29149/500000), (-29149/500000), (18111/250000), (-30411/1000000), (-18111/250000), (29149/500000), (-29149/500000)],
        [(-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000), (-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000)],
        [(30411/1000000), (29149/500000), (29149/500000), (-18111/250000), (30411/1000000), (18111/250000), (-29149/500000), (29149/500000)],
        [(1451/1000000), (-5313/1000000), (-5313/1000000), (29149/500000), (1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)]
      ]
    ],
    [
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ]
    ],
    [
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ]
    ],
    [
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ]
    ],
    [
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ]
    ]];
    let Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun k i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        ((((((raw b).getD k.val []).getD ((idx b).idxOf i.val) []).getD
          ((idx b).idxOf j.val) 0) : ℚ) : ℝ)
      else 0;
    let α : ℝ := 556 / 557;
    let δ : ℝ := 1 / 557;
    let Λ : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM;
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
    let rho : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i;
    let d : ℝ := 1 + z ^ 2;
    let b : ℝ := 1 - z ^ 2;
    let k : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4;
    let e : ℝ := 4 * z - d;
    let A48 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      ∑ l : Fin 8, (e ^ l.val * d ^ (7 - l.val)) • Cj l;
    let B48 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      ∑ l : Fin 8, (2 * (l.val : ℝ) * e ^ (l.val - 1) * d ^ (8 - l.val)) • Cj l;
    let Pclear : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      (9 * d ^ 20) • rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) b)) +
      (4 * α * z ^ 2 * k ^ 2 * d ^ 18) •
        (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM + (2 : ℝ) • Λ + 1) +
      ((α / 4 - δ) * k ^ 2 * d ^ 20) • 1 +
      (48 * z ^ 2 * k * d ^ 20) •
        rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) -
      (144 * z ^ 2 * b ^ 2 * d ^ 20) •
        rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) +
      (4 * z ^ 2 * k ^ 2 * d ^ 9 * (2 * d ^ 2 - 16 * z ^ 2)) • A48 +
      (8 * z ^ 3 * b ^ 2 * k ^ 2 * d ^ 8) • B48 -
      (16 * z ^ 4 * k ^ 2 * d ^ 9) • (Λ * A48 + A48 * Λ) -
      (16 * z ^ 4 * b ^ 2 * k ^ 2 / α) • (A48 * A48);
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let tab : Fin 8 → B557.Raw3 :=
      ![B557.P_g0, B557.P_g1, B557.P_g2, B557.P_g3,
        B557.P_g4, B557.P_g5, B557.P_g6, B557.P_g7];
    let den : Fin 8 → ℝ :=
      ![9677875000000000, 9677875000000000, 9677875000000000,
        9677875000000000, 557, 557, 557, 557];
    let Q : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        B557.pev (B557.pget (tab b)
          ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z / den b
      else 0;
    (∃ g : Fin 8, i.val ∈ idx g ∧ j.val ∈ idx g) →
      Q i j = Pclear i j := by
  exact same_group_row z i j hi
end CPhysUnit557DenseRow09ImagPolynomial280
