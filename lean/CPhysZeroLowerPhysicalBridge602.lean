import CPhysZeroLowerEvaluation602
import CPhysZeroLowerCoefficientCheck602
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroBlock0LowerMatching602
open CPhysZeroLowerCoefficients602
noncomputable def Dt (t : ℝ) : Mat24 := Matrix.diagonal (fun i : Fin 24 =>
    if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)

noncomputable def Uact (t : ℝ) : Mat24 :=
  let h : ℝ := 2 * t / (1 + t ^ 2)
  let Rh : Mat24 := CPhysOutputHermitianSymmetries134.R h
  let Kp : Mat24 := fun i j => deriv (fun u : ℝ =>
    (s u • (X * CPhysOutputHermitianSymmetries134.R u)) i j) h
  let V : Mat24 := (1 / 4 : ℝ) • (1 : Mat24) +
    (p h)⁻¹ • (G.transpose * G) + (h ^ 2)⁻¹ • (1 : Mat24)
  Rh.transpose * Rh - Kp - (1 / 100 : ℝ) • V

noncomputable def Chat (t : ℝ) : Mat24 :=
  ((1 - t) ^ 2)⁻¹ •
    (Dt t * (CPhysZeroFixedCorrection169Application.basis.transpose *
      ((8 * t ^ 2 * (1 - t ^ 2) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) • Uact t) *
        CPhysZeroFixedCorrection169Application.basis -
      (4 * (1 - t ^ 2) * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 * (1 + t ^ 2) ^ 2) •
        (t • CPhysZeroFixedCorrection169Application.primeMatrix t -
          CPhysZeroFixedCorrection169Application.evalMatrix t)) * Dt t)

noncomputable def Mrhs (t : ℝ) : Mat24 :=
  let r : ℝ := 1 + t ^ 2
  let b : ℝ := 1 - t ^ 2
  let k : ℝ := 3 * t ^ 4 + 10 * t ^ 2 + 3
  let Rt : Mat24 := CPhysZeroCurrentDerivativeClearing168.numerator t
  let Wt : Mat24 := X * Rt
  let Wtp : Mat24 := X * CPhysZeroCurrentDerivativeClearing168.numeratorp t
  let d : ℝ := 2 * t * r * k
  let dp : ℝ := (2 + 6 * t ^ 2) * k + 2 * t * r * (12 * t ^ 3 + 20 * t)
  (2 : ℝ) • (Rt.transpose * Rt) - b • (d • Wtp - dp • Wt) -
      ((1 / 100 : ℝ) * (2 * t ^ 2 * b ^ 2 * k ^ 2 +
        2 * b ^ 2 * k ^ 2 * r ^ 2)) • (1 : Mat24) -
      ((8 / 100 : ℝ) * t ^ 2 * k ^ 2 * r ^ 2) • (G.transpose * G)

theorem scaled_U_eq (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (8 * t ^ 2 * (1 - t ^ 2) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) • Uact t = Mrhs t :=
  CPhysZeroLowerPotentialClearing173.literal_zero_lower_potential_half_angle t ht0 ht1

noncomputable def ChatPoly (t : ℝ) : Mat24 :=
  ((1 - t) ^ 2)⁻¹ •
    (Dt t * (CPhysZeroFixedCorrection169Application.basis.transpose * Mrhs t *
        CPhysZeroFixedCorrection169Application.basis -
      (4 * (1 - t ^ 2) * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 * (1 + t ^ 2) ^ 2) •
        (t • CPhysZeroFixedCorrection169Application.primeMatrix t -
          CPhysZeroFixedCorrection169Application.evalMatrix t)) * Dt t)

theorem chat_eq_poly (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : Chat t = ChatPoly t := by
  unfold Chat ChatPoly
  rw [scaled_U_eq t ht0 ht1]

theorem numerator_half (t : ℝ) : CPhysZeroCurrentDerivativeClearing168.numerator t * O4 = (1/2 : ℝ) • Nev t := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin 24) (Fin 4) ℝ => M i j) (numerator_columns t)
  simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
  linarith
theorem numeratorp_half (t : ℝ) : CPhysZeroCurrentDerivativeClearing168.numeratorp t * O4 = (1/2 : ℝ) • Npev t := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin 24) (Fin 4) ℝ => M i j) (numeratorp_columns t)
  simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
  linarith
theorem num_gram (t : ℝ) :
    O4.transpose * (CPhysZeroCurrentDerivativeClearing168.numerator t).transpose *
      CPhysZeroCurrentDerivativeClearing168.numerator t * O4 = (1/4 : ℝ) • ((Nev t).transpose * Nev t) := by
  calc
    _ = (CPhysZeroCurrentDerivativeClearing168.numerator t * O4).transpose *
        (CPhysZeroCurrentDerivativeClearing168.numerator t * O4) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [numerator_half]; simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
theorem xl_integer : O4Z.transpose * XZ = CPhysZeroLowerCoefficientCheck602.xl := by decide +kernel
theorem gamma_integer : O4Z.transpose * O4Z = CPhysZeroLowerCoefficientCheck602.gamma := by decide +kernel
theorem ggram_integer : B0.transpose * B0 = CPhysZeroLowerCoefficientCheck602.ggram := by decide +kernel
theorem xl_cast : O4.transpose * X = Matrix.map CPhysZeroLowerCoefficientCheck602.xl (Int.cast : ℤ → ℝ) := by
  rw [O4_cast, X_cast]
  change O4Z.transpose.map (Int.cast : ℤ → ℝ) * XZ.map Int.cast = _
  rw [← CPhysZeroLowerCoefficients602.map_mul, xl_integer]
theorem gamma_cast : O4.transpose * O4 = Matrix.map CPhysZeroLowerCoefficientCheck602.gamma (Int.cast : ℤ → ℝ) := by
  rw [O4_cast]
  change O4Z.transpose.map (Int.cast : ℤ → ℝ) * O4Z.map Int.cast = _
  rw [← CPhysZeroLowerCoefficients602.map_mul, gamma_integer]
theorem ggram_cast : O4.transpose * G.transpose * G * O4 =
    (1/4 : ℝ) • Matrix.map CPhysZeroLowerCoefficientCheck602.ggram (Int.cast : ℤ → ℝ) := by
  calc
    _ = (G * O4).transpose * (G * O4) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [G_cast, O4_cast, Matrix.smul_mul, ← CPhysZeroLowerCoefficients602.map_mul, B0_integer]
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      change ((1/2 : ℝ) * (1/2)) • (B0.transpose.map (Int.cast : ℤ → ℝ) * B0.map Int.cast) = _
      rw [← CPhysZeroLowerCoefficients602.map_mul, ggram_integer]
      norm_num
theorem x_num (t : ℝ) : O4.transpose * X * CPhysZeroCurrentDerivativeClearing168.numerator t * O4 =
    (1/2 : ℝ) • (Matrix.map CPhysZeroLowerCoefficientCheck602.xl (Int.cast : ℤ → ℝ) * Nev t) := by
  rw [Matrix.mul_assoc, numerator_half, xl_cast, Matrix.mul_smul]
theorem x_nump (t : ℝ) : O4.transpose * X * CPhysZeroCurrentDerivativeClearing168.numeratorp t * O4 =
    (1/2 : ℝ) • (Matrix.map CPhysZeroLowerCoefficientCheck602.xl (Int.cast : ℤ → ℝ) * Npev t) := by
  rw [Matrix.mul_assoc, numeratorp_half, xl_cast, Matrix.mul_smul]
theorem numerator_data : N = CPhysZeroLowerCoefficientCheck602.nr := N_literal
theorem numeratorp_data : Np = CPhysZeroLowerCoefficientCheck602.nrp := Np_literal
theorem Hrestrict (a b : Fin 4) : CPhysZeroFixedCorrection169Application.polynomialMatrix (idx a) (idx b) = CPhysZeroCorrectionBlock0PoleDivisibility165.H0 a b := by
  fin_cases a <;> fin_cases b <;> rfl
theorem hs_0_0 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.evalMatrix t (idx 0) (idx 0) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hs 0 0) t := by
  unfold CPhysZeroFixedCorrection169Application.evalMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 0 0 = (Polynomial.C (173/256 : ℝ) + Polynomial.X * (Polynomial.C (211/256 : ℝ) + Polynomial.X * (Polynomial.C (-5035/256 : ℝ) + Polynomial.X * (Polynomial.C (4291/64 : ℝ) + Polynomial.X * (Polynomial.C (-22799/256 : ℝ) + Polynomial.X * (Polynomial.C (7991/256 : ℝ) + Polynomial.X * (Polynomial.C (5543/256 : ℝ) + Polynomial.X * (Polynomial.C (-65/8 : ℝ) + Polynomial.X * (Polynomial.C (523/256 : ℝ) + Polynomial.X * (Polynomial.C (-909/64 : ℝ) + Polynomial.X * (Polynomial.C (1945/256 : ℝ) + Polynomial.X * 0))))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hs 0 0 = [173, 211, -5035, 17164, -22799, 7991, 5543, -2080, 523, -3636, 1945] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hs, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] <;> ring
theorem hs_0_1 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.evalMatrix t (idx 0) (idx 1) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hs 0 1) t := by
  unfold CPhysZeroFixedCorrection169Application.evalMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 0 1 = (Polynomial.C (-1/16 : ℝ) + Polynomial.X * (Polynomial.C (1061/256 : ℝ) + Polynomial.X * (Polynomial.C (-2959/128 : ℝ) + Polynomial.X * (Polynomial.C (12649/256 : ℝ) + Polynomial.X * (Polynomial.C (-14241/256 : ℝ) + Polynomial.X * (Polynomial.C (1741/32 : ℝ) + Polynomial.X * (Polynomial.C (-13091/256 : ℝ) + Polynomial.X * (Polynomial.C (265/16 : ℝ) + Polynomial.X * (Polynomial.C (1761/128 : ℝ) + Polynomial.X * (Polynomial.C (-1067/128 : ℝ) + Polynomial.X * 0)))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hs 0 1 = [-16, 1061, -5918, 12649, -14241, 13928, -13091, 4240, 3522, -2134] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hs, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] <;> ring
theorem hs_0_2 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.evalMatrix t (idx 0) (idx 2) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hs 0 2) t := by
  unfold CPhysZeroFixedCorrection169Application.evalMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 0 2 = (Polynomial.C (15/128 : ℝ) + Polynomial.X * (Polynomial.C (-971/128 : ℝ) + Polynomial.X * (Polynomial.C (8711/256 : ℝ) + Polynomial.X * (Polynomial.C (-5599/128 : ℝ) + Polynomial.X * (Polynomial.C (-2211/256 : ℝ) + Polynomial.X * (Polynomial.C (17239/256 : ℝ) + Polynomial.X * (Polynomial.C (-12681/256 : ℝ) + Polynomial.X * (Polynomial.C (-1623/64 : ℝ) + Polynomial.X * (Polynomial.C (1851/32 : ℝ) + Polynomial.X * (Polynomial.C (-783/32 : ℝ) + Polynomial.X * 0)))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hs 0 2 = [30, -1942, 8711, -11198, -2211, 17239, -12681, -6492, 14808, -6264] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hs, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] <;> ring
theorem hs_0_3 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.evalMatrix t (idx 0) (idx 3) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hs 0 3) t := by
  unfold CPhysZeroFixedCorrection169Application.evalMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 0 3 = 0 by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hs 0 3 = [0] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hs, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] <;> ring
theorem hs_1_0 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.evalMatrix t (idx 1) (idx 0) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hs 1 0) t := by
  unfold CPhysZeroFixedCorrection169Application.evalMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 1 0 = (Polynomial.C (-1/16 : ℝ) + Polynomial.X * (Polynomial.C (1061/256 : ℝ) + Polynomial.X * (Polynomial.C (-2959/128 : ℝ) + Polynomial.X * (Polynomial.C (12649/256 : ℝ) + Polynomial.X * (Polynomial.C (-14241/256 : ℝ) + Polynomial.X * (Polynomial.C (1741/32 : ℝ) + Polynomial.X * (Polynomial.C (-13091/256 : ℝ) + Polynomial.X * (Polynomial.C (265/16 : ℝ) + Polynomial.X * (Polynomial.C (1761/128 : ℝ) + Polynomial.X * (Polynomial.C (-1067/128 : ℝ) + Polynomial.X * 0)))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hs 1 0 = [-16, 1061, -5918, 12649, -14241, 13928, -13091, 4240, 3522, -2134] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hs, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] <;> ring
theorem hs_1_1 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.evalMatrix t (idx 1) (idx 1) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hs 1 1) t := by
  unfold CPhysZeroFixedCorrection169Application.evalMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 1 1 = (Polynomial.C (-7/256 : ℝ) + Polynomial.X * (Polynomial.C (347/256 : ℝ) + Polynomial.X * (Polynomial.C (-339/256 : ℝ) + Polynomial.X * (Polynomial.C (-3271/256 : ℝ) + Polynomial.X * (Polynomial.C (5817/256 : ℝ) + Polynomial.X * (Polynomial.C (-2683/256 : ℝ) + Polynomial.X * (Polynomial.C (255/16 : ℝ) + Polynomial.X * (Polynomial.C (-4615/128 : ℝ) + Polynomial.X * (Polynomial.C (5105/256 : ℝ) + Polynomial.X * 0))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hs 1 1 = [-7, 347, -339, -3271, 5817, -2683, 4080, -9230, 5105] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hs, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] <;> ring
theorem hs_1_2 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.evalMatrix t (idx 1) (idx 2) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hs 1 2) t := by
  unfold CPhysZeroFixedCorrection169Application.evalMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 1 2 = (Polynomial.C (39/64 : ℝ) + Polynomial.X * (Polynomial.C (-337/128 : ℝ) + Polynomial.X * (Polynomial.C (-1209/256 : ℝ) + Polynomial.X * (Polynomial.C (2863/256 : ℝ) + Polynomial.X * (Polynomial.C (2829/256 : ℝ) + Polynomial.X * (Polynomial.C (-9609/256 : ℝ) + Polynomial.X * (Polynomial.C (2171/128 : ℝ) + Polynomial.X * (Polynomial.C (1583/64 : ℝ) + Polynomial.X * (Polynomial.C (-641/32 : ℝ) + Polynomial.X * 0))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hs 1 2 = [156, -674, -1209, 2863, 2829, -9609, 4342, 6332, -5128] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hs, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] <;> ring
theorem hs_1_3 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.evalMatrix t (idx 1) (idx 3) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hs 1 3) t := by
  unfold CPhysZeroFixedCorrection169Application.evalMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 1 3 = 0 by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hs 1 3 = [0] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hs, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] <;> ring
theorem hs_2_0 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.evalMatrix t (idx 2) (idx 0) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hs 2 0) t := by
  unfold CPhysZeroFixedCorrection169Application.evalMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 2 0 = (Polynomial.C (15/128 : ℝ) + Polynomial.X * (Polynomial.C (-971/128 : ℝ) + Polynomial.X * (Polynomial.C (8711/256 : ℝ) + Polynomial.X * (Polynomial.C (-5599/128 : ℝ) + Polynomial.X * (Polynomial.C (-2211/256 : ℝ) + Polynomial.X * (Polynomial.C (17239/256 : ℝ) + Polynomial.X * (Polynomial.C (-12681/256 : ℝ) + Polynomial.X * (Polynomial.C (-1623/64 : ℝ) + Polynomial.X * (Polynomial.C (1851/32 : ℝ) + Polynomial.X * (Polynomial.C (-783/32 : ℝ) + Polynomial.X * 0)))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hs 2 0 = [30, -1942, 8711, -11198, -2211, 17239, -12681, -6492, 14808, -6264] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hs, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] <;> ring
theorem hs_2_1 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.evalMatrix t (idx 2) (idx 1) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hs 2 1) t := by
  unfold CPhysZeroFixedCorrection169Application.evalMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 2 1 = (Polynomial.C (39/64 : ℝ) + Polynomial.X * (Polynomial.C (-337/128 : ℝ) + Polynomial.X * (Polynomial.C (-1209/256 : ℝ) + Polynomial.X * (Polynomial.C (2863/256 : ℝ) + Polynomial.X * (Polynomial.C (2829/256 : ℝ) + Polynomial.X * (Polynomial.C (-9609/256 : ℝ) + Polynomial.X * (Polynomial.C (2171/128 : ℝ) + Polynomial.X * (Polynomial.C (1583/64 : ℝ) + Polynomial.X * (Polynomial.C (-641/32 : ℝ) + Polynomial.X * 0))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hs 2 1 = [156, -674, -1209, 2863, 2829, -9609, 4342, 6332, -5128] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hs, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] <;> ring
theorem hs_2_2 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.evalMatrix t (idx 2) (idx 2) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hs 2 2) t := by
  unfold CPhysZeroFixedCorrection169Application.evalMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 2 2 = (Polynomial.C (-159/256 : ℝ) + Polynomial.X * (Polynomial.C (1411/256 : ℝ) + Polynomial.X * (Polynomial.C (-3949/256 : ℝ) + Polynomial.X * (Polynomial.C (2229/128 : ℝ) + Polynomial.X * (Polynomial.C (3213/128 : ℝ) + Polynomial.X * (Polynomial.C (-10071/256 : ℝ) + Polynomial.X * (Polynomial.C (-2179/64 : ℝ) + Polynomial.X * (Polynomial.C (8127/256 : ℝ) + Polynomial.X * (Polynomial.C (2439/256 : ℝ) + Polynomial.X * 0))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hs 2 2 = [-159, 1411, -3949, 4458, 6426, -10071, -8716, 8127, 2439] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hs, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] <;> ring
theorem hs_2_3 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.evalMatrix t (idx 2) (idx 3) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hs 2 3) t := by
  unfold CPhysZeroFixedCorrection169Application.evalMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 2 3 = 0 by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hs 2 3 = [0] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hs, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] <;> ring
theorem hs_3_0 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.evalMatrix t (idx 3) (idx 0) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hs 3 0) t := by
  unfold CPhysZeroFixedCorrection169Application.evalMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 3 0 = 0 by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hs 3 0 = [0] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hs, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] <;> ring
theorem hs_3_1 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.evalMatrix t (idx 3) (idx 1) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hs 3 1) t := by
  unfold CPhysZeroFixedCorrection169Application.evalMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 3 1 = 0 by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hs 3 1 = [0] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hs, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] <;> ring
theorem hs_3_2 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.evalMatrix t (idx 3) (idx 2) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hs 3 2) t := by
  unfold CPhysZeroFixedCorrection169Application.evalMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 3 2 = 0 by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hs 3 2 = [0] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hs, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] <;> ring
theorem hs_3_3 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.evalMatrix t (idx 3) (idx 3) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hs 3 3) t := by
  unfold CPhysZeroFixedCorrection169Application.evalMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 3 3 = (Polynomial.C (249/256 : ℝ) + Polynomial.X * (Polynomial.C (-281/128 : ℝ) + Polynomial.X * (Polynomial.C (241/256 : ℝ) + Polynomial.X * (Polynomial.C (183/256 : ℝ) + Polynomial.X * (Polynomial.C (-57/64 : ℝ) + Polynomial.X * (Polynomial.C (-431/256 : ℝ) + Polynomial.X * (Polynomial.C (-305/256 : ℝ) + Polynomial.X * (Polynomial.C (49/128 : ℝ) + Polynomial.X * (Polynomial.C (677/256 : ℝ) + Polynomial.X * 0))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hs 3 3 = [249, -562, 241, 183, -228, -431, -305, 98, 677] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hs, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] <;> ring
theorem hs_eval (t : ℝ) (a b : Fin 4) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.evalMatrix t (idx a) (idx b) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hs a b) t := by
  fin_cases a <;> fin_cases b
  · exact hs_0_0 t
  · exact hs_0_1 t
  · exact hs_0_2 t
  · exact hs_0_3 t
  · exact hs_1_0 t
  · exact hs_1_1 t
  · exact hs_1_2 t
  · exact hs_1_3 t
  · exact hs_2_0 t
  · exact hs_2_1 t
  · exact hs_2_2 t
  · exact hs_2_3 t
  · exact hs_3_0 t
  · exact hs_3_1 t
  · exact hs_3_2 t
  · exact hs_3_3 t
theorem hsp_0_0 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.primeMatrix t (idx 0) (idx 0) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hsp 0 0) t := by
  unfold CPhysZeroFixedCorrection169Application.primeMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 0 0 = (Polynomial.C (173/256 : ℝ) + Polynomial.X * (Polynomial.C (211/256 : ℝ) + Polynomial.X * (Polynomial.C (-5035/256 : ℝ) + Polynomial.X * (Polynomial.C (4291/64 : ℝ) + Polynomial.X * (Polynomial.C (-22799/256 : ℝ) + Polynomial.X * (Polynomial.C (7991/256 : ℝ) + Polynomial.X * (Polynomial.C (5543/256 : ℝ) + Polynomial.X * (Polynomial.C (-65/8 : ℝ) + Polynomial.X * (Polynomial.C (523/256 : ℝ) + Polynomial.X * (Polynomial.C (-909/64 : ℝ) + Polynomial.X * (Polynomial.C (1945/256 : ℝ) + Polynomial.X * 0))))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hsp 0 0 = [211, -10070, 51492, -91196, 39955, 33258, -14560, 4184, -32724, 19450] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hsp, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X] <;> ring
theorem hsp_0_1 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.primeMatrix t (idx 0) (idx 1) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hsp 0 1) t := by
  unfold CPhysZeroFixedCorrection169Application.primeMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 0 1 = (Polynomial.C (-1/16 : ℝ) + Polynomial.X * (Polynomial.C (1061/256 : ℝ) + Polynomial.X * (Polynomial.C (-2959/128 : ℝ) + Polynomial.X * (Polynomial.C (12649/256 : ℝ) + Polynomial.X * (Polynomial.C (-14241/256 : ℝ) + Polynomial.X * (Polynomial.C (1741/32 : ℝ) + Polynomial.X * (Polynomial.C (-13091/256 : ℝ) + Polynomial.X * (Polynomial.C (265/16 : ℝ) + Polynomial.X * (Polynomial.C (1761/128 : ℝ) + Polynomial.X * (Polynomial.C (-1067/128 : ℝ) + Polynomial.X * 0)))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hsp 0 1 = [1061, -11836, 37947, -56964, 69640, -78546, 29680, 28176, -19206] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hsp, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X] <;> ring
theorem hsp_0_2 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.primeMatrix t (idx 0) (idx 2) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hsp 0 2) t := by
  unfold CPhysZeroFixedCorrection169Application.primeMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 0 2 = (Polynomial.C (15/128 : ℝ) + Polynomial.X * (Polynomial.C (-971/128 : ℝ) + Polynomial.X * (Polynomial.C (8711/256 : ℝ) + Polynomial.X * (Polynomial.C (-5599/128 : ℝ) + Polynomial.X * (Polynomial.C (-2211/256 : ℝ) + Polynomial.X * (Polynomial.C (17239/256 : ℝ) + Polynomial.X * (Polynomial.C (-12681/256 : ℝ) + Polynomial.X * (Polynomial.C (-1623/64 : ℝ) + Polynomial.X * (Polynomial.C (1851/32 : ℝ) + Polynomial.X * (Polynomial.C (-783/32 : ℝ) + Polynomial.X * 0)))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hsp 0 2 = [-1942, 17422, -33594, -8844, 86195, -76086, -45444, 118464, -56376] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hsp, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X] <;> ring
theorem hsp_0_3 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.primeMatrix t (idx 0) (idx 3) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hsp 0 3) t := by
  unfold CPhysZeroFixedCorrection169Application.primeMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 0 3 = 0 by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hsp 0 3 = [0] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hsp, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X] <;> ring
theorem hsp_1_0 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.primeMatrix t (idx 1) (idx 0) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hsp 1 0) t := by
  unfold CPhysZeroFixedCorrection169Application.primeMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 1 0 = (Polynomial.C (-1/16 : ℝ) + Polynomial.X * (Polynomial.C (1061/256 : ℝ) + Polynomial.X * (Polynomial.C (-2959/128 : ℝ) + Polynomial.X * (Polynomial.C (12649/256 : ℝ) + Polynomial.X * (Polynomial.C (-14241/256 : ℝ) + Polynomial.X * (Polynomial.C (1741/32 : ℝ) + Polynomial.X * (Polynomial.C (-13091/256 : ℝ) + Polynomial.X * (Polynomial.C (265/16 : ℝ) + Polynomial.X * (Polynomial.C (1761/128 : ℝ) + Polynomial.X * (Polynomial.C (-1067/128 : ℝ) + Polynomial.X * 0)))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hsp 1 0 = [1061, -11836, 37947, -56964, 69640, -78546, 29680, 28176, -19206] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hsp, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X] <;> ring
theorem hsp_1_1 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.primeMatrix t (idx 1) (idx 1) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hsp 1 1) t := by
  unfold CPhysZeroFixedCorrection169Application.primeMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 1 1 = (Polynomial.C (-7/256 : ℝ) + Polynomial.X * (Polynomial.C (347/256 : ℝ) + Polynomial.X * (Polynomial.C (-339/256 : ℝ) + Polynomial.X * (Polynomial.C (-3271/256 : ℝ) + Polynomial.X * (Polynomial.C (5817/256 : ℝ) + Polynomial.X * (Polynomial.C (-2683/256 : ℝ) + Polynomial.X * (Polynomial.C (255/16 : ℝ) + Polynomial.X * (Polynomial.C (-4615/128 : ℝ) + Polynomial.X * (Polynomial.C (5105/256 : ℝ) + Polynomial.X * 0))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hsp 1 1 = [347, -678, -9813, 23268, -13415, 24480, -64610, 40840] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hsp, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X] <;> ring
theorem hsp_1_2 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.primeMatrix t (idx 1) (idx 2) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hsp 1 2) t := by
  unfold CPhysZeroFixedCorrection169Application.primeMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 1 2 = (Polynomial.C (39/64 : ℝ) + Polynomial.X * (Polynomial.C (-337/128 : ℝ) + Polynomial.X * (Polynomial.C (-1209/256 : ℝ) + Polynomial.X * (Polynomial.C (2863/256 : ℝ) + Polynomial.X * (Polynomial.C (2829/256 : ℝ) + Polynomial.X * (Polynomial.C (-9609/256 : ℝ) + Polynomial.X * (Polynomial.C (2171/128 : ℝ) + Polynomial.X * (Polynomial.C (1583/64 : ℝ) + Polynomial.X * (Polynomial.C (-641/32 : ℝ) + Polynomial.X * 0))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hsp 1 2 = [-674, -2418, 8589, 11316, -48045, 26052, 44324, -41024] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hsp, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X] <;> ring
theorem hsp_1_3 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.primeMatrix t (idx 1) (idx 3) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hsp 1 3) t := by
  unfold CPhysZeroFixedCorrection169Application.primeMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 1 3 = 0 by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hsp 1 3 = [0] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hsp, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X] <;> ring
theorem hsp_2_0 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.primeMatrix t (idx 2) (idx 0) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hsp 2 0) t := by
  unfold CPhysZeroFixedCorrection169Application.primeMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 2 0 = (Polynomial.C (15/128 : ℝ) + Polynomial.X * (Polynomial.C (-971/128 : ℝ) + Polynomial.X * (Polynomial.C (8711/256 : ℝ) + Polynomial.X * (Polynomial.C (-5599/128 : ℝ) + Polynomial.X * (Polynomial.C (-2211/256 : ℝ) + Polynomial.X * (Polynomial.C (17239/256 : ℝ) + Polynomial.X * (Polynomial.C (-12681/256 : ℝ) + Polynomial.X * (Polynomial.C (-1623/64 : ℝ) + Polynomial.X * (Polynomial.C (1851/32 : ℝ) + Polynomial.X * (Polynomial.C (-783/32 : ℝ) + Polynomial.X * 0)))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hsp 2 0 = [-1942, 17422, -33594, -8844, 86195, -76086, -45444, 118464, -56376] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hsp, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X] <;> ring
theorem hsp_2_1 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.primeMatrix t (idx 2) (idx 1) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hsp 2 1) t := by
  unfold CPhysZeroFixedCorrection169Application.primeMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 2 1 = (Polynomial.C (39/64 : ℝ) + Polynomial.X * (Polynomial.C (-337/128 : ℝ) + Polynomial.X * (Polynomial.C (-1209/256 : ℝ) + Polynomial.X * (Polynomial.C (2863/256 : ℝ) + Polynomial.X * (Polynomial.C (2829/256 : ℝ) + Polynomial.X * (Polynomial.C (-9609/256 : ℝ) + Polynomial.X * (Polynomial.C (2171/128 : ℝ) + Polynomial.X * (Polynomial.C (1583/64 : ℝ) + Polynomial.X * (Polynomial.C (-641/32 : ℝ) + Polynomial.X * 0))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hsp 2 1 = [-674, -2418, 8589, 11316, -48045, 26052, 44324, -41024] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hsp, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X] <;> ring
theorem hsp_2_2 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.primeMatrix t (idx 2) (idx 2) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hsp 2 2) t := by
  unfold CPhysZeroFixedCorrection169Application.primeMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 2 2 = (Polynomial.C (-159/256 : ℝ) + Polynomial.X * (Polynomial.C (1411/256 : ℝ) + Polynomial.X * (Polynomial.C (-3949/256 : ℝ) + Polynomial.X * (Polynomial.C (2229/128 : ℝ) + Polynomial.X * (Polynomial.C (3213/128 : ℝ) + Polynomial.X * (Polynomial.C (-10071/256 : ℝ) + Polynomial.X * (Polynomial.C (-2179/64 : ℝ) + Polynomial.X * (Polynomial.C (8127/256 : ℝ) + Polynomial.X * (Polynomial.C (2439/256 : ℝ) + Polynomial.X * 0))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hsp 2 2 = [1411, -7898, 13374, 25704, -50355, -52296, 56889, 19512] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hsp, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X] <;> ring
theorem hsp_2_3 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.primeMatrix t (idx 2) (idx 3) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hsp 2 3) t := by
  unfold CPhysZeroFixedCorrection169Application.primeMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 2 3 = 0 by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hsp 2 3 = [0] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hsp, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X] <;> ring
theorem hsp_3_0 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.primeMatrix t (idx 3) (idx 0) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hsp 3 0) t := by
  unfold CPhysZeroFixedCorrection169Application.primeMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 3 0 = 0 by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hsp 3 0 = [0] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hsp, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X] <;> ring
theorem hsp_3_1 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.primeMatrix t (idx 3) (idx 1) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hsp 3 1) t := by
  unfold CPhysZeroFixedCorrection169Application.primeMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 3 1 = 0 by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hsp 3 1 = [0] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hsp, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X] <;> ring
theorem hsp_3_2 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.primeMatrix t (idx 3) (idx 2) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hsp 3 2) t := by
  unfold CPhysZeroFixedCorrection169Application.primeMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 3 2 = 0 by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hsp 3 2 = [0] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hsp, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X] <;> ring
theorem hsp_3_3 (t : ℝ) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.primeMatrix t (idx 3) (idx 3) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hsp 3 3) t := by
  unfold CPhysZeroFixedCorrection169Application.primeMatrix
  rw [Hrestrict]
  rw [show CPhysZeroCorrectionBlock0PoleDivisibility165.H0 3 3 = (Polynomial.C (249/256 : ℝ) + Polynomial.X * (Polynomial.C (-281/128 : ℝ) + Polynomial.X * (Polynomial.C (241/256 : ℝ) + Polynomial.X * (Polynomial.C (183/256 : ℝ) + Polynomial.X * (Polynomial.C (-57/64 : ℝ) + Polynomial.X * (Polynomial.C (-431/256 : ℝ) + Polynomial.X * (Polynomial.C (-305/256 : ℝ) + Polynomial.X * (Polynomial.C (49/128 : ℝ) + Polynomial.X * (Polynomial.C (677/256 : ℝ) + Polynomial.X * 0))))))))) by rfl]
  rw [show CPhysZeroLowerCoefficientCheck602.hsp 3 3 = [-562, 482, 549, -912, -2155, -1830, 686, 5416] by rfl]
  norm_num [CPhysZeroLowerCoefficientCheck602.hsp, CPhysZeroCorrectionBlock0PoleDivisibility165.H0,
    B557.pev_cons, B557.pev_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X] <;> ring
theorem hsp_eval (t : ℝ) (a b : Fin 4) : (256 : ℝ) * CPhysZeroFixedCorrection169Application.primeMatrix t (idx a) (idx b) =
    B557.pev (CPhysZeroLowerCoefficientCheck602.hsp a b) t := by
  fin_cases a <;> fin_cases b
  · exact hsp_0_0 t
  · exact hsp_0_1 t
  · exact hsp_0_2 t
  · exact hsp_0_3 t
  · exact hsp_1_0 t
  · exact hsp_1_1 t
  · exact hsp_1_2 t
  · exact hsp_1_3 t
  · exact hsp_2_0 t
  · exact hsp_2_1 t
  · exact hsp_2_2 t
  · exact hsp_2_3 t
  · exact hsp_3_0 t
  · exact hsp_3_1 t
  · exact hsp_3_2 t
  · exact hsp_3_3 t
end CPhysZeroBlock0LowerMatching602
