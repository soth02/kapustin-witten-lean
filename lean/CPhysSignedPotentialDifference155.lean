import CPhysCurrentCoefficientDerivative146
import CPhysOutputHermitianSymmetries134
import CPhysOutputYV0Algebra152

set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace CPhysSignedPotentialDifference155
open KWCPhys363 CPhysOutputHermitianSymmetries134
open CPhysOutputFrameCommutators134 CPhysOutputPotentialAlgebra134

theorem Nw_square : Nw * Nw = -(1 : Mat8) := by
  ext i k
  simp only [Nw, signedMatrix_mul_apply]
  fin_cases i <;> fin_cases k <;> simp [signedMatrix, Matrix.one_apply]

theorem Y_square : Y * Y = -(1 : Mat24) := by
  rw [Y, KWCPhysFrame007.kr_mul, Nw_square, Matrix.one_mul,
    KWCPhysFrame007.kr_neg_left, kr_one_one]

theorem YXY : Y * (X * Y) = X := by
  rw [← mul_assoc, ← neg_eq_iff_eq_neg.mpr XY_anticommute, neg_mul,
    mul_assoc, Y_square, mul_neg, mul_one, neg_neg]

theorem XYY : (X * Y) * Y = -X := by
  rw [mul_assoc, Y_square, mul_neg, mul_one]

theorem XYXY : (X * Y) * (X * Y) = -(1 : Mat24) := by
  rw [mul_assoc, YXY, X_square]

theorem B_square (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    B h * B h = -(p h)⁻¹ • (1 : Mat24) := by
  have hs := s_ne_zero h hh0 hh1
  have hp := ne_of_gt (CPhysCurrentCoefficientDerivative146.p_pos h hh0 hh1)
  have hsq := CPhysCurrentCoefficientDerivative146.s_square h hh0 hh1
  have hc : (h / s h) * (h / s h) + 1 = (p h)⁻¹ := by
    field_simp [hs, hp]
    unfold p at *
    nlinarith
  rw [B_formula h hs]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
    Y_square, YXY, XYY, XYXY, smul_neg]
  calc _ = -((h / s h) * (h / s h) + 1) • (1 : Mat24) := by module
    _ = _ := by rw [hc]

theorem Pm_B_anticommute (h : ℝ) (hs : s h ≠ 0) :
    Pm h * B h + B h * Pm h = 0 := by
  have hy : Y * V0 h = -(V0 h * Y) :=
    eq_neg_of_add_eq_zero_left (CPhysOutputYV0Algebra152.Y_V0_anticommute h)
  have hxy : X * Y = -(Y * X) := XY_anticommute
  have hvxy : V0 h * (X * Y) = (X * Y) * V0 h := by
    rw [← mul_assoc, ← neg_eq_iff_eq_neg.mpr (XV_eq h), neg_mul,
      mul_assoc, ← neg_eq_iff_eq_neg.mpr hy, mul_neg, neg_neg, ← mul_assoc]
  have hxvy : (X * V0 h) * Y = -((X * Y) * V0 h) := by
    rw [mul_assoc, ← neg_eq_iff_eq_neg.mpr hy, mul_neg, ← mul_assoc]
  have hyxv : Y * (X * V0 h) = -((X * Y) * V0 h) := by
    rw [← mul_assoc, ← neg_eq_iff_eq_neg.mpr hxy, neg_mul]
  have hxvxy : (X * V0 h) * (X * Y) = V0 h * Y := by
    rw [← mul_assoc, XV_eq, neg_mul, mul_assoc, X_square, mul_neg,
      mul_one, neg_neg]
  have hxyxv : (X * Y) * (X * V0 h) = Y * V0 h := by
    rw [mul_assoc, ← mul_assoc Y X, ← neg_eq_iff_eq_neg.mpr hxy,
      neg_mul, mul_neg, ← mul_assoc, ← mul_assoc X X, X_square,
      neg_mul, one_mul, neg_mul, neg_neg]
  have hc : s h * (h / s h) = h := by field_simp
  rw [Pm_formula, B_formula h hs]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
    hvxy, hxvy, hyxv, hxvxy, hxyxv, hy, smul_neg]
  simp only [smul_add, smul_sub, smul_smul, smul_neg, hc, div_mul_cancel₀ h hs]
  module

theorem R_B_identity (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    (R h).transpose * B h + B h * R h =
      -(2 * (p h)⁻¹) • F h - B h := by
  have hs := s_ne_zero h hh0 hh1
  simp only [R, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_mul, F_skew, B_skew h hs, neg_mul_neg, Pm_symm,
    Matrix.transpose_smul, Matrix.transpose_one, add_mul, sub_mul,
    mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [mul_assoc, ← mul_assoc (B h) (B h), B_square h hh0 hh1]
  simp only [mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
  have ha := Pm_B_anticommute h hs
  calc _ = -(2 * (p h)⁻¹) • F h - B h +
      (Pm h * B h + B h * Pm h) := by module
    _ = _ := by rw [ha, add_zero]

theorem lift_one : lift (1 : Mat24) = (1 : Matrix (Fin 24) (Fin 24) ℂ) := by
  ext i j
  simp [lift, Matrix.one_apply]

theorem current_derivative_difference (n : ℤ) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    (fun i j => deriv (fun u : ℝ =>
      ((s u : ℂ) • (lift X * (lift (R u) + (Complex.I * (n : ℂ)) • lift (B u)))) i j) h) -
    (fun i j => deriv (fun u : ℝ =>
      ((s u : ℂ) • (lift X * (lift (R u) + (Complex.I * (0 : ℂ)) • lift (B u)))) i j) h) =
      -(Complex.I * (n : ℂ)) • lift (B h) := by
  have hs := s_ne_zero h hh0 hh1
  have hb : lift X * lift Y - ((h / s h : ℝ) : ℂ) • lift Y = -lift (B h) := by
    rw [B_formula h hs, lift_sub, lift_smul, lift_mul]
    module
  ext i j
  have dn := (CPhysCurrentCoefficientDerivative146.literal_current_entry_hasDerivAt
    n h hh0 hh1 i j).deriv
  have dz := (CPhysCurrentCoefficientDerivative146.literal_current_entry_hasDerivAt
    0 h hh0 hh1 i j).deriv
  simp only [Int.cast_zero] at dz
  change deriv (fun u : ℝ => ((s u : ℂ) • (lift X *
      (lift (R u) + (Complex.I * (n : ℂ)) • lift (B u)))) i j) h = _ at dn
  change deriv (fun u : ℝ => ((s u : ℂ) • (lift X *
      (lift (R u) + (Complex.I * (0 : ℂ)) • lift (B u)))) i j) h = _ at dz
  change deriv (fun u : ℝ => ((s u : ℂ) • (lift X *
      (lift (R u) + (Complex.I * (n : ℂ)) • lift (B u)))) i j) h -
    deriv (fun u : ℝ => ((s u : ℂ) • (lift X *
      (lift (R u) + (Complex.I * (0 : ℂ)) • lift (B u)))) i j) h = _
  rw [dn, dz]
  simp only [Int.cast_zero, mul_zero, zero_smul, zero_add,
    Matrix.add_apply, Matrix.sub_apply]
  have he : (lift X * lift Y - ((h / s h : ℝ) : ℂ) • lift Y) *
      ((Complex.I * (n : ℂ)) • 1 + lift G + (a h : ℂ) • lift L) -
      (lift X * lift Y - ((h / s h : ℝ) : ℂ) • lift Y) *
        (lift G + (a h : ℂ) • lift L) =
      -(Complex.I * (n : ℂ)) • lift (B h) := by
    simp only [mul_add, mul_smul_comm, mul_one]
    rw [hb]
    module
  have hei := congrArg (fun A : Matrix (Fin 24) (Fin 24) ℂ => A i j) he
  simp only [Matrix.sub_apply] at hei
  let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ)
  let Yc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (Y i j : ℂ)
  let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ)
  let Lc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (L i j : ℂ)
  change ((Xc * Yc - ((h / s h : ℝ) : ℂ) • Yc) *
      ((Complex.I * (n : ℂ)) • 1 + Gc + (a h : ℂ) • Lc)) i j -
    ((Xc * Yc - ((h / s h : ℝ) : ℂ) • Yc) *
      (Gc + (a h : ℂ) • Lc)) i j =
    (-(Complex.I * (n : ℂ)) • lift (B h)) i j at hei
  dsimp only [Xc, Yc, Gc, Lc] at hei
  linear_combination hei

theorem literal_signed_potential_difference
    (n : ℤ) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let Z : ℤ → ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun m u =>
      lift (R u) + (Complex.I * (m : ℂ)) • lift (B u)
    let K : ℤ → ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun m u =>
      (s u : ℂ) • (lift X * Z m u)
    let Kp : ℤ → Matrix (Fin 24) (Fin 24) ℂ := fun m i j =>
      deriv (fun u : ℝ => K m u i j) h
    let Fn : ℤ → Matrix (Fin 24) (Fin 24) ℂ := fun m =>
      lift (F h) + (Complex.I * (m : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ)
    ((Z n h).conjTranspose * Z n h - Kp n) -
      ((Z 0 h).conjTranspose * Z 0 h - Kp 0) =
      -((p h)⁻¹ : ℂ) • (Fn n * Fn n - Fn 0 * Fn 0) := by
  intro Z K Kp Fn
  have hs := s_ne_zero h hh0 hh1
  have hd : Kp n - Kp 0 = -(Complex.I * (n : ℂ)) • lift (B h) := by
    simpa only [Kp, K, Z, Int.cast_zero] using
      current_derivative_difference n h hh0 hh1
  have hbb : lift (B h) * lift (B h) =
      -((p h)⁻¹ : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) := by
    rw [← lift_mul, B_square h hh0 hh1, lift_smul, lift_one]
    simp
  have hrb : lift (R h).transpose * lift (B h) + lift (B h) * lift (R h) =
      -(2 * ((p h)⁻¹ : ℂ)) • lift (F h) - lift (B h) := by
    rw [← lift_mul, ← lift_mul, ← lift_add, R_B_identity h hh0 hh1,
      lift_sub, lift_smul]
    push_cast
    rfl
  have hz : (Z n h).conjTranspose = lift (R h).transpose +
      (Complex.I * (n : ℂ)) • lift (B h) := by
    dsimp [Z]
    rw [Matrix.conjTranspose_add, lift_conjTranspose,
      complex_mode_hermitian n (B h) (B_skew h hs)]
  have hz0 : Z 0 h = lift (R h) := by simp [Z]
  have hfn0 : Fn 0 = lift (F h) := by simp [Fn]
  rw [hz, hz0, hfn0, lift_conjTranspose]
  change ((lift (R h).transpose + (Complex.I * (n : ℂ)) • lift (B h)) *
      (lift (R h) + (Complex.I * (n : ℂ)) • lift (B h)) - Kp n) -
      (lift (R h).transpose * lift (R h) - Kp 0) = -((p h)⁻¹ : ℂ) •
    ((lift (F h) + (Complex.I * (n : ℂ)) • 1) *
      (lift (F h) + (Complex.I * (n : ℂ)) • 1) - lift (F h) * lift (F h))
  have he :
      (lift (R h).transpose + (Complex.I * (n : ℂ)) • lift (B h)) *
        (lift (R h) + (Complex.I * (n : ℂ)) • lift (B h)) -
        lift (R h).transpose * lift (R h) =
      (Complex.I * (n : ℂ)) •
        (lift (R h).transpose * lift (B h) + lift (B h) * lift (R h)) +
        ((Complex.I * (n : ℂ)) * (Complex.I * (n : ℂ))) •
          (lift (B h) * lift (B h)) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    module
  rw [hrb, hbb] at he
  calc _ = ((lift (R h).transpose + (Complex.I * (n : ℂ)) • lift (B h)) *
      (lift (R h) + (Complex.I * (n : ℂ)) • lift (B h)) -
      lift (R h).transpose * lift (R h)) - (Kp n - Kp 0) := by abel
    _ = _ := by
      rw [he, hd]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        mul_one, one_mul, smul_add, smul_sub]
      module
end CPhysSignedPotentialDifference155
