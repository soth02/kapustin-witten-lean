import CPhysOutputPotentialAlgebra134
import CPhysOutputFrameCommutators134
import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace CPhysOutputHermitianSymmetries134
open KWCPhys363 CPhysOutputFrameCommutators134 CPhysOutputPotentialAlgebra134

noncomputable def B (h : ℝ) : Mat24 := (M h).transpose * C h
noncomputable def F (h : ℝ) : Mat24 := G + a h • L
noncomputable def Pm (h : ℝ) : Mat24 := (M h).transpose * V0 h
noncomputable def R (h : ℝ) : Mat24 := B h * F h + Pm h - (1/2 : ℝ) • (1 : Mat24)
noncomputable def D (h : ℝ) : Mat24 := s h • (X * B h)
noncomputable def lift (A : Mat24) : Matrix (Fin 24) (Fin 24) ℂ := A.map Complex.ofRealHom

theorem s_ne_zero (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : s h ≠ 0 := by
  apply ne_of_gt
  apply Real.sqrt_pos.2
  unfold p
  nlinarith

theorem M_transpose (h : ℝ) : (M h).transpose = h • (1 : Mat24) - s h • X := by
  simp [M, Matrix.transpose_add, Matrix.transpose_smul, X_skew, sub_eq_add_neg]

theorem B_formula (h : ℝ) (hs : s h ≠ 0) : B h = (h / s h) • Y - X * Y := by
  unfold B C
  rw [M_transpose]
  simp only [sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, one_mul]
  rw [inv_mul_cancel₀ hs, one_smul, div_eq_mul_inv]
  module

theorem XY_skew : (X * Y).transpose = -(X * Y) := by
  rw [Matrix.transpose_mul, Y_skew, X_skew, neg_mul_neg]
  exact (neg_eq_iff_eq_neg.mpr XY_anticommute).symm

theorem F_skew (h : ℝ) : (F h).transpose = -F h := by
  rw [F, Matrix.transpose_add, Matrix.transpose_smul,
    KWCPhysFrame007.G_skew, KWCPhysFrame007.L_skew]
  module

theorem XY_F_commute (h : ℝ) : (X * Y) * F h = F h * (X * Y) := by
  have hg := sub_eq_zero.mp XY_G_commutator
  have hl : (X * Y) * L = L * (X * Y) := by
    rw [mul_assoc, Y_L_commute, ← mul_assoc, X_L_commute, mul_assoc]
  simp only [F, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hg, hl]

theorem Y_F_commutator (h : ℝ) : Y * F h - F h * Y = X := by
  simp only [F, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Y_L_commute]
  calc Y * G + a h • (L * Y) - (G * Y + a h • (L * Y))
      = Y * G - G * Y := by abel
    _ = X := Y_G_commutator

theorem B_skew (h : ℝ) (hs : s h ≠ 0) : (B h).transpose = -B h := by
  rw [B_formula h hs]
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Y_skew, XY_skew]
  module

theorem D_formula (h : ℝ) (hs : s h ≠ 0) : D h = h • (X * Y) + s h • Y := by
  unfold D
  rw [B_formula h hs]
  simp only [mul_sub, mul_smul_comm, ← mul_assoc, X_square, neg_mul, one_mul,
    smul_sub, smul_smul, smul_neg, sub_neg_eq_add, smul_add]
  have hc : s h * (h / s h) = h := by field_simp
  rw [hc]

theorem D_skew (h : ℝ) (hs : s h ≠ 0) : (D h).transpose = -D h := by
  rw [D_formula h hs]
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, XY_skew, Y_skew]
  module

theorem D_F_commutator (h : ℝ) (hs : s h ≠ 0) :
    D h * F h - F h * D h = s h • X := by
  rw [D_formula h hs]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, XY_F_commute]
  calc h • (F h * (X * Y)) + s h • (Y * F h) -
      (h • (F h * (X * Y)) + s h • (F h * Y))
      = s h • (Y * F h - F h * Y) := by module
    _ = s h • X := by rw [Y_F_commutator]

theorem B_F_commutator (h : ℝ) (hs : s h ≠ 0) :
    B h * F h - F h * B h = (h / s h) • X := by
  rw [B_formula h hs]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, XY_F_commute]
  calc (h / s h) • (Y * F h) - F h * (X * Y) -
      ((h / s h) • (F h * Y) - F h * (X * Y))
      = (h / s h) • (Y * F h - F h * Y) := by module
    _ = (h / s h) • X := by rw [Y_F_commutator]

theorem Pm_formula (h : ℝ) : Pm h = h • V0 h - s h • (X * V0 h) := by
  simp only [Pm, M_transpose, sub_mul, smul_mul_assoc, one_mul]

theorem XV_eq (h : ℝ) : X * V0 h = -(V0 h * X) := by
  exact eq_neg_of_add_eq_zero_left (X_V0_anticommute h)

theorem Pm_symm (h : ℝ) : (Pm h).transpose = Pm h := by
  rw [Pm_formula]
  simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
    V0_transpose, X_skew, mul_neg, ← XV_eq]

theorem X_Pm_anticommute (h : ℝ) : X * Pm h + Pm h * X = 0 := by
  rw [Pm_formula]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  have hv : (X * V0 h) * X = V0 h := by
    rw [XV_eq, neg_mul, mul_assoc, X_square, mul_neg, mul_one, neg_neg]
  rw [← mul_assoc X X, X_square, neg_mul, one_mul, hv, XV_eq]
  module

theorem X_Pm_symm (h : ℝ) : (X * Pm h).transpose = X * Pm h := by
  rw [Matrix.transpose_mul, Pm_symm, X_skew, mul_neg]
  have hp := eq_neg_of_add_eq_zero_left (X_Pm_anticommute h)
  rw [hp]

theorem real_current_transpose (h : ℝ) (hs : s h ≠ 0) :
    (s h • (X * R h)).transpose = s h • (X * R h) := by
  have he : s h • (X * R h) =
      D h * F h + s h • (X * Pm h) - (s h / 2) • X := by
    simp only [R, mul_sub, mul_add, mul_smul_comm, mul_one,
      smul_sub, smul_add, smul_smul, D, smul_mul_assoc, mul_assoc]
    congr 1
    congr 1
    ring
  rw [he]
  rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
    F_skew, D_skew h hs, neg_mul_neg, Matrix.transpose_smul, X_Pm_symm,
    Matrix.transpose_smul, X_skew, smul_neg]
  have hc := D_F_commutator h hs
  rw [sub_eq_iff_eq_add] at hc
  rw [hc]
  module

theorem real_output_defect (h : ℝ) (hs : s h ≠ 0) :
    R h - (R h).transpose = (h / s h) • X := by
  simp only [R, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
    F_skew, B_skew h hs, neg_mul_neg, Pm_symm, Matrix.transpose_smul,
    Matrix.transpose_one]
  calc B h * F h + Pm h - (1 / 2 : ℝ) • (1 : Mat24) -
      (F h * B h + Pm h - (1 / 2 : ℝ) • (1 : Mat24))
      = B h * F h - F h * B h := by abel
    _ = (h / s h) • X := B_F_commutator h hs

theorem lift_add (A E : Mat24) : lift (A + E) = lift A + lift E := by
  exact map_add Complex.ofRealHom.mapMatrix A E
theorem lift_sub (A E : Mat24) : lift (A - E) = lift A - lift E := by
  exact map_sub Complex.ofRealHom.mapMatrix A E
theorem lift_neg (A : Mat24) : lift (-A) = -lift A := by
  exact map_neg Complex.ofRealHom.mapMatrix A
theorem lift_mul (A E : Mat24) : lift (A * E) = lift A * lift E := by
  exact map_mul Complex.ofRealHom.mapMatrix A E
theorem lift_smul (r : ℝ) (A : Mat24) : lift (r • A) = (r : ℂ) • lift A := by
  ext i j
  simp [lift, Matrix.smul_apply, smul_eq_mul]
theorem lift_conjTranspose (A : Mat24) : (lift A).conjTranspose = lift A.transpose := by
  ext i j
  simp [lift, Matrix.conjTranspose_apply, Matrix.transpose_apply]

theorem mode_star (n : ℤ) : star (Complex.I * (n : ℂ)) = -(Complex.I * (n : ℂ)) := by
  simp

theorem complex_mode_hermitian (n : ℤ) (E : Mat24) (he : E.transpose = -E) :
    ((Complex.I * (n : ℂ)) • lift E).conjTranspose =
      (Complex.I * (n : ℂ)) • lift E := by
  rw [Matrix.conjTranspose_smul, mode_star, lift_conjTranspose, he, lift_neg,
    neg_smul_neg]

theorem complex_current (n : ℤ) (h : ℝ) (hs : s h ≠ 0) :
    ((s h : ℂ) • (lift X * (lift (R h) +
      (Complex.I * (n : ℂ)) • lift (B h)))).conjTranspose =
      (s h : ℂ) • (lift X * (lift (R h) +
      (Complex.I * (n : ℂ)) • lift (B h))) := by
  have he : (s h : ℂ) • (lift X * (lift (R h) +
      (Complex.I * (n : ℂ)) • lift (B h))) =
      lift (s h • (X * R h)) + (Complex.I * (n : ℂ)) • lift (D h) := by
    simp only [mul_add, smul_add, mul_smul_comm, D, lift_smul, lift_mul]
    rw [smul_comm]
  rw [he, Matrix.conjTranspose_add, lift_conjTranspose,
    real_current_transpose h hs, complex_mode_hermitian n (D h) (D_skew h hs)]

theorem complex_output (n : ℤ) (h : ℝ) (hs : s h ≠ 0) :
    (lift (R h) + (Complex.I * (n : ℂ)) • lift (B h)) -
      (lift (R h) + (Complex.I * (n : ℂ)) • lift (B h)).conjTranspose =
      ((h / s h : ℝ) : ℂ) • lift X := by
  rw [Matrix.conjTranspose_add, lift_conjTranspose,
    complex_mode_hermitian n (B h) (B_skew h hs)]
  calc lift (R h) + (Complex.I * (n : ℂ)) • lift (B h) -
      (lift (R h).transpose + (Complex.I * (n : ℂ)) • lift (B h))
      = lift (R h - (R h).transpose) := by rw [lift_sub]; abel
    _ = ((h / s h : ℝ) : ℂ) • lift X := by rw [real_output_defect h hs, lift_smul]

theorem literal_current_hermitian
    (n : ℤ) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let B : Mat24 := (M h).transpose * C h
    let R : Mat24 := B * (G + a h • L) +
      (M h).transpose * V0 h - (1 / 2 : ℝ) • (1 : Mat24)
    let Z : Matrix (Fin 24) (Fin 24) ℂ :=
      fun i j => (R i j : ℂ) + Complex.I * (n : ℂ) * (B i j : ℂ)
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ)
    let K : Matrix (Fin 24) (Fin 24) ℂ := (s h : ℂ) • (Xc * Z)
    K.conjTranspose = K := by
  exact complex_current n h (s_ne_zero h hh0 hh1)
theorem literal_output_skew_defect
    (n : ℤ) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let B : Mat24 := (M h).transpose * C h
    let R : Mat24 := B * (G + a h • L) +
      (M h).transpose * V0 h - (1 / 2 : ℝ) • (1 : Mat24)
    let Z : Matrix (Fin 24) (Fin 24) ℂ :=
      fun i j => (R i j : ℂ) + Complex.I * (n : ℂ) * (B i j : ℂ)
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ)
    Z - Z.conjTranspose = ((h / s h : ℝ) : ℂ) • Xc := by
  exact complex_output n h (s_ne_zero h hh0 hh1)
end CPhysOutputHermitianSymmetries134
