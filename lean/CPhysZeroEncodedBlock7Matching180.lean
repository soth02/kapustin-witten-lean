import CPhysZeroPhysicalScaledCongruence176
import CPhysZeroLowerPotentialClearing173
import B557Sound
import DZBg7P
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroEncodedBlock7Matching180
theorem pA_0_0 : B557.pget BZB.P_zbg7 0 0 = [28512, 114048, 361152, 874368, 1542816, 2255616, 2623104, 2255616, 1542816, 874368, 361152, 114048, 28512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eA_0_0 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg7 0 0) t = (1600 : ℝ) *
      ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) •
        Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) (20 : Fin 24) (20 : Fin 24) := by
  rw [pA_0_0, Matrix.smul_apply, Matrix.diagonal_apply]
  rw [if_pos rfl]
  rw [show CPhysZeroCertificateBasis163.gammaR 20 = (1 : ℝ) from rfl]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul]
  push_cast
  ring
theorem pA_0_1 : B557.pget BZB.P_zbg7 0 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eA_0_1 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg7 0 1) t = (1600 : ℝ) *
      ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) •
        Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) (20 : Fin 24) (21 : Fin 24) := by
  rw [pA_0_1, Matrix.smul_apply, Matrix.diagonal_apply]
  rw [if_neg (by decide)]
  
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul]
  push_cast
  ring
theorem pA_0_2 : B557.pget BZB.P_zbg7 0 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eA_0_2 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg7 0 2) t = (1600 : ℝ) *
      ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) •
        Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) (20 : Fin 24) (22 : Fin 24) := by
  rw [pA_0_2, Matrix.smul_apply, Matrix.diagonal_apply]
  rw [if_neg (by decide)]
  
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul]
  push_cast
  ring
theorem pA_0_3 : B557.pget BZB.P_zbg7 0 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eA_0_3 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg7 0 3) t = (1600 : ℝ) *
      ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) •
        Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) (20 : Fin 24) (23 : Fin 24) := by
  rw [pA_0_3, Matrix.smul_apply, Matrix.diagonal_apply]
  rw [if_neg (by decide)]
  
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul]
  push_cast
  ring
theorem pA_1_0 : B557.pget BZB.P_zbg7 1 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eA_1_0 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg7 1 0) t = (1600 : ℝ) *
      ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) •
        Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) (21 : Fin 24) (20 : Fin 24) := by
  rw [pA_1_0, Matrix.smul_apply, Matrix.diagonal_apply]
  rw [if_neg (by decide)]
  
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul]
  push_cast
  ring
theorem pA_1_1 : B557.pget BZB.P_zbg7 1 1 = [57024, 228096, 722304, 1748736, 3085632, 4511232, 5246208, 4511232, 3085632, 1748736, 722304, 228096, 57024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eA_1_1 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg7 1 1) t = (1600 : ℝ) *
      ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) •
        Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) (21 : Fin 24) (21 : Fin 24) := by
  rw [pA_1_1, Matrix.smul_apply, Matrix.diagonal_apply]
  rw [if_pos rfl]
  rw [show CPhysZeroCertificateBasis163.gammaR 21 = (2 : ℝ) from rfl]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul]
  push_cast
  ring
theorem pA_1_2 : B557.pget BZB.P_zbg7 1 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eA_1_2 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg7 1 2) t = (1600 : ℝ) *
      ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) •
        Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) (21 : Fin 24) (22 : Fin 24) := by
  rw [pA_1_2, Matrix.smul_apply, Matrix.diagonal_apply]
  rw [if_neg (by decide)]
  
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul]
  push_cast
  ring
theorem pA_1_3 : B557.pget BZB.P_zbg7 1 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eA_1_3 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg7 1 3) t = (1600 : ℝ) *
      ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) •
        Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) (21 : Fin 24) (23 : Fin 24) := by
  rw [pA_1_3, Matrix.smul_apply, Matrix.diagonal_apply]
  rw [if_neg (by decide)]
  
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul]
  push_cast
  ring
theorem pA_2_0 : B557.pget BZB.P_zbg7 2 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eA_2_0 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg7 2 0) t = (1600 : ℝ) *
      ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) •
        Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) (22 : Fin 24) (20 : Fin 24) := by
  rw [pA_2_0, Matrix.smul_apply, Matrix.diagonal_apply]
  rw [if_neg (by decide)]
  
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul]
  push_cast
  ring
theorem pA_2_1 : B557.pget BZB.P_zbg7 2 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eA_2_1 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg7 2 1) t = (1600 : ℝ) *
      ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) •
        Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) (22 : Fin 24) (21 : Fin 24) := by
  rw [pA_2_1, Matrix.smul_apply, Matrix.diagonal_apply]
  rw [if_neg (by decide)]
  
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul]
  push_cast
  ring
theorem pA_2_2 : B557.pget BZB.P_zbg7 2 2 = [28512, 114048, 361152, 874368, 1542816, 2255616, 2623104, 2255616, 1542816, 874368, 361152, 114048, 28512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eA_2_2 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg7 2 2) t = (1600 : ℝ) *
      ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) •
        Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) (22 : Fin 24) (22 : Fin 24) := by
  rw [pA_2_2, Matrix.smul_apply, Matrix.diagonal_apply]
  rw [if_pos rfl]
  rw [show CPhysZeroCertificateBasis163.gammaR 22 = (1 : ℝ) from rfl]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul]
  push_cast
  ring
theorem pA_2_3 : B557.pget BZB.P_zbg7 2 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eA_2_3 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg7 2 3) t = (1600 : ℝ) *
      ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) •
        Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) (22 : Fin 24) (23 : Fin 24) := by
  rw [pA_2_3, Matrix.smul_apply, Matrix.diagonal_apply]
  rw [if_neg (by decide)]
  
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul]
  push_cast
  ring
theorem pA_3_0 : B557.pget BZB.P_zbg7 3 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eA_3_0 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg7 3 0) t = (1600 : ℝ) *
      ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) •
        Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) (23 : Fin 24) (20 : Fin 24) := by
  rw [pA_3_0, Matrix.smul_apply, Matrix.diagonal_apply]
  rw [if_neg (by decide)]
  
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul]
  push_cast
  ring
theorem pA_3_1 : B557.pget BZB.P_zbg7 3 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eA_3_1 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg7 3 1) t = (1600 : ℝ) *
      ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) •
        Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) (23 : Fin 24) (21 : Fin 24) := by
  rw [pA_3_1, Matrix.smul_apply, Matrix.diagonal_apply]
  rw [if_neg (by decide)]
  
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul]
  push_cast
  ring
theorem pA_3_2 : B557.pget BZB.P_zbg7 3 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eA_3_2 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg7 3 2) t = (1600 : ℝ) *
      ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) •
        Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) (23 : Fin 24) (22 : Fin 24) := by
  rw [pA_3_2, Matrix.smul_apply, Matrix.diagonal_apply]
  rw [if_neg (by decide)]
  
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul]
  push_cast
  ring
theorem pA_3_3 : B557.pget BZB.P_zbg7 3 3 = [57024, 228096, 722304, 1748736, 3085632, 4511232, 5246208, 4511232, 3085632, 1748736, 722304, 228096, 57024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eA_3_3 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg7 3 3) t = (1600 : ℝ) *
      ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2) •
        Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) (23 : Fin 24) (23 : Fin 24) := by
  rw [pA_3_3, Matrix.smul_apply, Matrix.diagonal_apply]
  rw [if_pos rfl]
  rw [show CPhysZeroCertificateBasis163.gammaR 23 = (2 : ℝ) from rfl]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul]
  push_cast
  ring
theorem pB_0_0 : B557.pget BZB.P_zbg7 0 4 = [-36225, -186750, 615300, -2336025, 3733825, -7927400, 1343425, -2395525, -10640925, 21843575, 538825, 11984025, 5305975, -18686125, -5485925, -10826975, 1004650, 4405675, 2988375, 3574500, 632700, 551025, 0] := by decide +kernel
theorem eB_0_0 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 0 4) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (20 : Fin 24) (20 : Fin 24) := by
  have h1 : (1 - t) ≠ 0 := by intro h; linarith
  have hev : CPhysZeroFixedCorrection169Application.evalMatrix t 20 20 =
      Polynomial.eval t ((Polynomial.C (161/256 : Real) + Polynomial.X * (Polynomial.C (347/256 : Real) + Polynomial.X * (Polynomial.C (-2827/128 : Real) + Polynomial.X * (Polynomial.C (18949/256 : Real) + Polynomial.X * (Polynomial.C (-25613/256 : Real) + Polynomial.X * (Polynomial.C (301/8 : Real) + Polynomial.X * (Polynomial.C (6037/256 : Real) + Polynomial.X * (Polynomial.C (-2693/256 : Real) + Polynomial.X * (Polynomial.C (115/32 : Real) + Polynomial.X * (Polynomial.C (-4535/256 : Real) + Polynomial.X * (Polynomial.C (2449/256 : Real) + Polynomial.X * 0))))))))))) : Polynomial ℝ) := rfl
  have hD : CPhysZeroFixedCorrection169Application.localIndex 20 = 0 := rfl
  rw [pB_0_0, Matrix.smul_apply, Matrix.mul_diagonal, hev, hD]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Fin.isValue]
  try rw [if_pos rfl]
  try field_simp
  try ring
theorem eBt_0_0 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 4 0) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (20 : Fin 24) (20 : Fin 24) := by
  rw [show B557.pget BZB.P_zbg7 4 0 = B557.pget BZB.P_zbg7 0 4 by decide +kernel]
  exact eB_0_0 t ht1
theorem pB_0_1 : B557.pget BZB.P_zbg7 0 5 = [-11925, 510300, -1378425, 2823075, -5913575, 1157100, 1322900, -11977400, 21018425, -3222225, -6790250, 27012450, -18665775, -1471325, 8852100, -25477600, 4206000, 1464425, -2006325, 7619475, -633150, 1561725, 0] := by decide +kernel
theorem eB_0_1 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 0 5) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (20 : Fin 24) (21 : Fin 24) := by
  have h1 : (1 - t) ≠ 0 := by intro h; linarith
  have hev : CPhysZeroFixedCorrection169Application.evalMatrix t 20 21 =
      Polynomial.eval t ((Polynomial.C (53/256 : Real) + Polynomial.X * (Polynomial.C (-1187/128 : Real) + Polynomial.X * (Polynomial.C (10415/256 : Real) + Polynomial.X * (Polynomial.C (-13615/256 : Real) + Polynomial.X * (Polynomial.C (-451/64 : Real) + Polynomial.X * (Polynomial.C (9911/128 : Real) + Polynomial.X * (Polynomial.C (-15151/256 : Real) + Polynomial.X * (Polynomial.C (-7101/256 : Real) + Polynomial.X * (Polynomial.C (2087/32 : Real) + Polynomial.X * (Polynomial.C (-6941/256 : Real) + Polynomial.X * 0)))))))))) : Polynomial ℝ) := rfl
  have hD : CPhysZeroFixedCorrection169Application.localIndex 21 = 1 := rfl
  rw [pB_0_1, Matrix.smul_apply, Matrix.mul_diagonal, hev, hD]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Fin.isValue]
  try rw [if_neg (by decide)]
  try field_simp
  try ring
theorem eBt_0_1 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 5 0) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (20 : Fin 24) (21 : Fin 24) := by
  rw [show B557.pget BZB.P_zbg7 5 0 = B557.pget BZB.P_zbg7 0 5 by decide +kernel]
  exact eB_0_1 t ht1
theorem pB_0_2 : B557.pget BZB.P_zbg7 0 6 = [-6300, 275850, -1011975, 2532900, -6177400, 8252150, -9034950, 8578575, 6730175, -10878150, 17705000, -27676725, 6709875, -2024250, -4815050, 18323925, -6871375, 4897300, -2843025, -1758675, -384975, -522900, 0] := by decide +kernel
theorem eB_0_2 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 0 6) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (20 : Fin 24) (22 : Fin 24) := by
  have h1 : (1 - t) ≠ 0 := by intro h; linarith
  have hev : CPhysZeroFixedCorrection169Application.evalMatrix t 20 22 =
      Polynomial.eval t ((Polynomial.C (7/64 : Real) + Polynomial.X * (Polynomial.C (-641/128 : Real) + Polynomial.X * (Polynomial.C (6819/256 : Real) + Polynomial.X * (Polynomial.C (-7107/128 : Real) + Polynomial.X * (Polynomial.C (7837/128 : Real) + Polynomial.X * (Polynomial.C (-7659/128 : Real) + Polynomial.X * (Polynomial.C (15357/256 : Real) + Polynomial.X * (Polynomial.C (-6451/256 : Real) + Polynomial.X * (Polynomial.C (-2937/256 : Real) + Polynomial.X * (Polynomial.C (581/64 : Real) + Polynomial.X * 0)))))))))) : Polynomial ℝ) := rfl
  have hD : CPhysZeroFixedCorrection169Application.localIndex 22 = 2 := rfl
  rw [pB_0_2, Matrix.smul_apply, Matrix.mul_diagonal, hev, hD]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Fin.isValue]
  try rw [if_neg (by decide)]
  try field_simp
  try ring
theorem eBt_0_2 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 6 0) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (20 : Fin 24) (22 : Fin 24) := by
  rw [show B557.pget BZB.P_zbg7 6 0 = B557.pget BZB.P_zbg7 0 6 by decide +kernel]
  exact eB_0_2 t ht1
theorem pB_0_3 : B557.pget BZB.P_zbg7 0 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eB_0_3 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 0 7) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (20 : Fin 24) (23 : Fin 24) := by
  have h1 : (1 - t) ≠ 0 := by intro h; linarith
  have hev : CPhysZeroFixedCorrection169Application.evalMatrix t 20 23 =
      Polynomial.eval t (0 : Polynomial ℝ) := rfl
  have hD : CPhysZeroFixedCorrection169Application.localIndex 23 = 3 := rfl
  rw [pB_0_3, Matrix.smul_apply, Matrix.mul_diagonal, hev, hD]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Fin.isValue]
  try rw [if_neg (by decide)]
  try field_simp
  try ring
theorem eBt_0_3 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 7 0) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (20 : Fin 24) (23 : Fin 24) := by
  rw [show B557.pget BZB.P_zbg7 7 0 = B557.pget BZB.P_zbg7 0 7 by decide +kernel]
  exact eB_0_3 t ht1
theorem pB_1_0 : B557.pget BZB.P_zbg7 1 4 = [-11925, 498375, -880050, 1943025, -3970550, -2813450, -1490550, -13467950, 7550475, 4328250, -2462000, 24550450, 5884675, 4413350, 13265450, -12212150, -8006150, -6541725, -8548050, -928575, -1561725, 0, 0] := by decide +kernel
theorem eB_1_0 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 1 4) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (21 : Fin 24) (20 : Fin 24) := by
  have h1 : (1 - t) ≠ 0 := by intro h; linarith
  have hev : CPhysZeroFixedCorrection169Application.evalMatrix t 21 20 =
      Polynomial.eval t ((Polynomial.C (53/256 : Real) + Polynomial.X * (Polynomial.C (-1187/128 : Real) + Polynomial.X * (Polynomial.C (10415/256 : Real) + Polynomial.X * (Polynomial.C (-13615/256 : Real) + Polynomial.X * (Polynomial.C (-451/64 : Real) + Polynomial.X * (Polynomial.C (9911/128 : Real) + Polynomial.X * (Polynomial.C (-15151/256 : Real) + Polynomial.X * (Polynomial.C (-7101/256 : Real) + Polynomial.X * (Polynomial.C (2087/32 : Real) + Polynomial.X * (Polynomial.C (-6941/256 : Real) + Polynomial.X * 0)))))))))) : Polynomial ℝ) := rfl
  have hD : CPhysZeroFixedCorrection169Application.localIndex 20 = 0 := rfl
  rw [pB_1_0, Matrix.smul_apply, Matrix.mul_diagonal, hev, hD]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Fin.isValue]
  try rw [if_pos rfl]
  try field_simp
  try ring
theorem eBt_1_0 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 4 1) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (21 : Fin 24) (20 : Fin 24) := by
  rw [show B557.pget BZB.P_zbg7 4 1 = B557.pget BZB.P_zbg7 1 4 by decide +kernel]
  exact eB_1_0 t ht1
theorem pB_1_1 : B557.pget BZB.P_zbg7 1 5 = [39375, -201150, 609225, -1174500, 320350, -2890350, -9061525, -5062375, -8452175, 5801000, 38389075, 39744675, 35030925, 17670450, -22925875, -30665025, -26814600, -20904750, -7535700, -3367575, -648675, 0, 0] := by decide +kernel
theorem eB_1_1 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 1 5) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (21 : Fin 24) (21 : Fin 24) := by
  have h1 : (1 - t) ≠ 0 := by intro h; linarith
  have hev : CPhysZeroFixedCorrection169Application.evalMatrix t 21 21 =
      Polynomial.eval t ((Polynomial.C (-175/256 : Real) + Polynomial.X * (Polynomial.C (311/64 : Real) + Polynomial.X * (Polynomial.C (-3679/256 : Real) + Polynomial.X * (Polynomial.C (35/2 : Real) + Polynomial.X * (Polynomial.C (7229/256 : Real) + Polynomial.X * (Polynomial.C (-5623/128 : Real) + Polynomial.X * (Polynomial.C (-1237/32 : Real) + Polynomial.X * (Polynomial.C (9201/256 : Real) + Polynomial.X * (Polynomial.C (2883/256 : Real) + Polynomial.X * 0))))))))) : Polynomial ℝ) := rfl
  have hD : CPhysZeroFixedCorrection169Application.localIndex 21 = 1 := rfl
  rw [pB_1_1, Matrix.smul_apply, Matrix.mul_diagonal, hev, hD]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Fin.isValue]
  try rw [if_neg (by decide)]
  try field_simp
  try ring
theorem eBt_1_1 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 5 1) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (21 : Fin 24) (21 : Fin 24) := by
  rw [show B557.pget BZB.P_zbg7 5 1 = B557.pget BZB.P_zbg7 1 5 by decide +kernel]
  exact eB_1_1 t ht1
theorem pB_1_2 : B557.pget BZB.P_zbg7 1 6 = [36900, -55575, -294225, -530250, -1909225, -2206750, 150575, -4027625, 5075950, 1780800, -5499575, 14081775, 1909600, 4945550, 9875725, -11061075, -6514050, -7126425, -6894900, -1125225, -1261575, 0, 0] := by decide +kernel
theorem eB_1_2 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 1 6) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (21 : Fin 24) (22 : Fin 24) := by
  have h1 : (1 - t) ≠ 0 := by intro h; linarith
  have hev : CPhysZeroFixedCorrection169Application.evalMatrix t 21 22 =
      Polynomial.eval t ((Polynomial.C (-41/64 : Real) + Polynomial.X * (Polynomial.C (575/256 : Real) + Polynomial.X * (Polynomial.C (1579/256 : Real) + Polynomial.X * (Polynomial.C (-1635/128 : Real) + Polynomial.X * (Polynomial.C (-2975/256 : Real) + Polynomial.X * (Polynomial.C (10593/256 : Real) + Polynomial.X * (Polynomial.C (-1381/64 : Real) + Polynomial.X * (Polynomial.C (-6213/256 : Real) + Polynomial.X * (Polynomial.C (5607/256 : Real) + Polynomial.X * 0))))))))) : Polynomial ℝ) := rfl
  have hD : CPhysZeroFixedCorrection169Application.localIndex 22 = 2 := rfl
  rw [pB_1_2, Matrix.smul_apply, Matrix.mul_diagonal, hev, hD]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Fin.isValue]
  try rw [if_neg (by decide)]
  try field_simp
  try ring
theorem eBt_1_2 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 6 1) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (21 : Fin 24) (22 : Fin 24) := by
  rw [show B557.pget BZB.P_zbg7 6 1 = B557.pget BZB.P_zbg7 1 6 by decide +kernel]
  exact eB_1_2 t ht1
theorem pB_1_3 : B557.pget BZB.P_zbg7 1 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eB_1_3 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 1 7) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (21 : Fin 24) (23 : Fin 24) := by
  have h1 : (1 - t) ≠ 0 := by intro h; linarith
  have hev : CPhysZeroFixedCorrection169Application.evalMatrix t 21 23 =
      Polynomial.eval t (0 : Polynomial ℝ) := rfl
  have hD : CPhysZeroFixedCorrection169Application.localIndex 23 = 3 := rfl
  rw [pB_1_3, Matrix.smul_apply, Matrix.mul_diagonal, hev, hD]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Fin.isValue]
  try rw [if_neg (by decide)]
  try field_simp
  try ring
theorem eBt_1_3 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 7 1) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (21 : Fin 24) (23 : Fin 24) := by
  rw [show B557.pget BZB.P_zbg7 7 1 = B557.pget BZB.P_zbg7 1 7 by decide +kernel]
  exact eB_1_3 t ht1
theorem pB_2_0 : B557.pget BZB.P_zbg7 2 4 = [-6300, 269550, -742425, 1790475, -4386925, 3865225, -5169725, 3408850, 10139025, -739125, 16965875, -10710850, -4000975, -6025225, -10840275, 7483650, 612275, 5509575, 2666550, 907875, 522900, 0, 0] := by decide +kernel
theorem eB_2_0 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 2 4) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (22 : Fin 24) (20 : Fin 24) := by
  have h1 : (1 - t) ≠ 0 := by intro h; linarith
  have hev : CPhysZeroFixedCorrection169Application.evalMatrix t 22 20 =
      Polynomial.eval t ((Polynomial.C (7/64 : Real) + Polynomial.X * (Polynomial.C (-641/128 : Real) + Polynomial.X * (Polynomial.C (6819/256 : Real) + Polynomial.X * (Polynomial.C (-7107/128 : Real) + Polynomial.X * (Polynomial.C (7837/128 : Real) + Polynomial.X * (Polynomial.C (-7659/128 : Real) + Polynomial.X * (Polynomial.C (15357/256 : Real) + Polynomial.X * (Polynomial.C (-6451/256 : Real) + Polynomial.X * (Polynomial.C (-2937/256 : Real) + Polynomial.X * (Polynomial.C (581/64 : Real) + Polynomial.X * 0)))))))))) : Polynomial ℝ) := rfl
  have hD : CPhysZeroFixedCorrection169Application.localIndex 20 = 0 := rfl
  rw [pB_2_0, Matrix.smul_apply, Matrix.mul_diagonal, hev, hD]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Fin.isValue]
  try rw [if_pos rfl]
  try field_simp
  try ring
theorem eBt_2_0 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 4 2) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (22 : Fin 24) (20 : Fin 24) := by
  rw [show B557.pget BZB.P_zbg7 4 2 = B557.pget BZB.P_zbg7 2 4 by decide +kernel]
  exact eB_2_0 t ht1
theorem pB_2_1 : B557.pget BZB.P_zbg7 2 5 = [36900, -55575, -294225, -530250, -1909225, -2206750, 150575, -4027625, 5075950, 1780800, -5499575, 14081775, 1909600, 4945550, 9875725, -11061075, -6514050, -7126425, -6894900, -1125225, -1261575, 0, 0] := by decide +kernel
theorem eB_2_1 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 2 5) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (22 : Fin 24) (21 : Fin 24) := by
  have h1 : (1 - t) ≠ 0 := by intro h; linarith
  have hev : CPhysZeroFixedCorrection169Application.evalMatrix t 22 21 =
      Polynomial.eval t ((Polynomial.C (-41/64 : Real) + Polynomial.X * (Polynomial.C (575/256 : Real) + Polynomial.X * (Polynomial.C (1579/256 : Real) + Polynomial.X * (Polynomial.C (-1635/128 : Real) + Polynomial.X * (Polynomial.C (-2975/256 : Real) + Polynomial.X * (Polynomial.C (10593/256 : Real) + Polynomial.X * (Polynomial.C (-1381/64 : Real) + Polynomial.X * (Polynomial.C (-6213/256 : Real) + Polynomial.X * (Polynomial.C (5607/256 : Real) + Polynomial.X * 0))))))))) : Polynomial ℝ) := rfl
  have hD : CPhysZeroFixedCorrection169Application.localIndex 21 = 1 := rfl
  rw [pB_2_1, Matrix.smul_apply, Matrix.mul_diagonal, hev, hD]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Fin.isValue]
  try rw [if_neg (by decide)]
  try field_simp
  try ring
theorem eBt_2_1 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 5 2) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (22 : Fin 24) (21 : Fin 24) := by
  rw [show B557.pget BZB.P_zbg7 5 2 = B557.pget BZB.P_zbg7 2 5 by decide +kernel]
  exact eB_2_1 t ht1
theorem pB_2_2 : B557.pget BZB.P_zbg7 2 6 = [2475, -60075, -102300, 334800, -506425, 3699225, -862950, 6039475, -2949675, -2983875, -2173600, -4620875, 16153875, 1491775, 12656450, -648475, -10391800, -1315050, -8685600, -272925, -1476450, 0, 0] := by decide +kernel
theorem eB_2_2 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 2 6) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (22 : Fin 24) (22 : Fin 24) := by
  have h1 : (1 - t) ≠ 0 := by intro h; linarith
  have hev : CPhysZeroFixedCorrection169Application.evalMatrix t 22 22 =
      Polynomial.eval t ((Polynomial.C (-11/256 : Real) + Polynomial.X * (Polynomial.C (289/256 : Real) + Polynomial.X * (Polynomial.C (-7/64 : Real) + Polynomial.X * (Polynomial.C (-471/32 : Real) + Polynomial.X * (Polynomial.C (1475/64 : Real) + Polynomial.X * (Polynomial.C (-663/64 : Real) + Polynomial.X * (Polynomial.C (2777/128 : Real) + Polynomial.X * (Polynomial.C (-11911/256 : Real) + Polynomial.X * (Polynomial.C (3281/128 : Real) + Polynomial.X * 0))))))))) : Polynomial ℝ) := rfl
  have hD : CPhysZeroFixedCorrection169Application.localIndex 22 = 2 := rfl
  rw [pB_2_2, Matrix.smul_apply, Matrix.mul_diagonal, hev, hD]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Fin.isValue]
  try rw [if_neg (by decide)]
  try field_simp
  try ring
theorem eBt_2_2 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 6 2) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (22 : Fin 24) (22 : Fin 24) := by
  rw [show B557.pget BZB.P_zbg7 6 2 = B557.pget BZB.P_zbg7 2 6 by decide +kernel]
  exact eB_2_2 t ht1
theorem pB_2_3 : B557.pget BZB.P_zbg7 2 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eB_2_3 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 2 7) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (22 : Fin 24) (23 : Fin 24) := by
  have h1 : (1 - t) ≠ 0 := by intro h; linarith
  have hev : CPhysZeroFixedCorrection169Application.evalMatrix t 22 23 =
      Polynomial.eval t (0 : Polynomial ℝ) := rfl
  have hD : CPhysZeroFixedCorrection169Application.localIndex 23 = 3 := rfl
  rw [pB_2_3, Matrix.smul_apply, Matrix.mul_diagonal, hev, hD]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Fin.isValue]
  try rw [if_neg (by decide)]
  try field_simp
  try ring
theorem eBt_2_3 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 7 2) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (22 : Fin 24) (23 : Fin 24) := by
  rw [show B557.pget BZB.P_zbg7 7 2 = B557.pget BZB.P_zbg7 2 7 by decide +kernel]
  exact eB_2_3 t ht1
theorem pB_3_0 : B557.pget BZB.P_zbg7 3 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eB_3_0 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 3 4) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (23 : Fin 24) (20 : Fin 24) := by
  have h1 : (1 - t) ≠ 0 := by intro h; linarith
  have hev : CPhysZeroFixedCorrection169Application.evalMatrix t 23 20 =
      Polynomial.eval t (0 : Polynomial ℝ) := rfl
  have hD : CPhysZeroFixedCorrection169Application.localIndex 20 = 0 := rfl
  rw [pB_3_0, Matrix.smul_apply, Matrix.mul_diagonal, hev, hD]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Fin.isValue]
  try rw [if_pos rfl]
  try field_simp
  try ring
theorem eBt_3_0 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 4 3) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (23 : Fin 24) (20 : Fin 24) := by
  rw [show B557.pget BZB.P_zbg7 4 3 = B557.pget BZB.P_zbg7 3 4 by decide +kernel]
  exact eB_3_0 t ht1
theorem pB_3_1 : B557.pget BZB.P_zbg7 3 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eB_3_1 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 3 5) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (23 : Fin 24) (21 : Fin 24) := by
  have h1 : (1 - t) ≠ 0 := by intro h; linarith
  have hev : CPhysZeroFixedCorrection169Application.evalMatrix t 23 21 =
      Polynomial.eval t (0 : Polynomial ℝ) := rfl
  have hD : CPhysZeroFixedCorrection169Application.localIndex 21 = 1 := rfl
  rw [pB_3_1, Matrix.smul_apply, Matrix.mul_diagonal, hev, hD]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Fin.isValue]
  try rw [if_neg (by decide)]
  try field_simp
  try ring
theorem eBt_3_1 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 5 3) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (23 : Fin 24) (21 : Fin 24) := by
  rw [show B557.pget BZB.P_zbg7 5 3 = B557.pget BZB.P_zbg7 3 5 by decide +kernel]
  exact eB_3_1 t ht1
theorem pB_3_2 : B557.pget BZB.P_zbg7 3 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem eB_3_2 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 3 6) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (23 : Fin 24) (22 : Fin 24) := by
  have h1 : (1 - t) ≠ 0 := by intro h; linarith
  have hev : CPhysZeroFixedCorrection169Application.evalMatrix t 23 22 =
      Polynomial.eval t (0 : Polynomial ℝ) := rfl
  have hD : CPhysZeroFixedCorrection169Application.localIndex 22 = 2 := rfl
  rw [pB_3_2, Matrix.smul_apply, Matrix.mul_diagonal, hev, hD]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Fin.isValue]
  try rw [if_neg (by decide)]
  try field_simp
  try ring
theorem eBt_3_2 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 6 3) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (23 : Fin 24) (22 : Fin 24) := by
  rw [show B557.pget BZB.P_zbg7 6 3 = B557.pget BZB.P_zbg7 3 6 by decide +kernel]
  exact eB_3_2 t ht1
theorem pB_3_3 : B557.pget BZB.P_zbg7 3 7 = [-58275, 22050, -294225, 125400, -90550, 278750, 1399325, 1177125, 3054275, 4318500, 4814625, 5185175, 2257675, -1203050, -3636125, -5308925, -4182800, -2609850, -1477200, -372375, -173925, 0, 0] := by decide +kernel
theorem eB_3_3 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 3 7) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (23 : Fin 24) (23 : Fin 24) := by
  have h1 : (1 - t) ≠ 0 := by intro h; linarith
  have hev : CPhysZeroFixedCorrection169Application.evalMatrix t 23 23 =
      Polynomial.eval t ((Polynomial.C (259/256 : Real) + Polynomial.X * (Polynomial.C (-77/32 : Real) + Polynomial.X * (Polynomial.C (295/256 : Real) + Polynomial.X * (Polynomial.C (55/64 : Real) + Polynomial.X * (Polynomial.C (-257/256 : Real) + Polynomial.X * (Polynomial.C (-247/128 : Real) + Polynomial.X * (Polynomial.C (-11/8 : Real) + Polynomial.X * (Polynomial.C (109/256 : Real) + Polynomial.X * (Polynomial.C (773/256 : Real) + Polynomial.X * 0))))))))) : Polynomial ℝ) := rfl
  have hD : CPhysZeroFixedCorrection169Application.localIndex 23 = 3 := rfl
  rw [pB_3_3, Matrix.smul_apply, Matrix.mul_diagonal, hev, hD]
  simp only [B557.pev_cons, B557.pev_nil, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Fin.isValue]
  try rw [if_neg (by decide)]
  try field_simp
  try ring
theorem eBt_3_3 (t : ℝ) (ht1 : t < 1) :
    B557.pev (B557.pget BZB.P_zbg7 7 3) t = (1600 : ℝ) *
      ((-4 * (1 + t ^ 2) * (1 + t) ^ 2 * (3 * t ^ 4 + 10 * t ^ 2 + 3) ^ 2 / (1 - t)) •
        (CPhysZeroFixedCorrection169Application.evalMatrix t *
          Matrix.diagonal (fun i : Fin 24 =>
            if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1 : ℝ) else 1 - t)))
        (23 : Fin 24) (23 : Fin 24) := by
  rw [show B557.pget BZB.P_zbg7 7 3 = B557.pget BZB.P_zbg7 3 7 by decide +kernel]
  exact eB_3_3 t ht1
/-- The C region (value/value entries) of block 7, stated with the actual `U` of the telescope. -/
theorem regionC (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (i j : Fin 4) :
  let ρ : ℝ := 1 + t ^ 2;
  let k : ℝ := 3 * t ^ 4 + 10 * t ^ 2 + 3;
  let h : ℝ := 2 * t / ρ;
  let O : Mat24 := CPhysZeroFixedCorrection169Application.basis;
  let D : Mat24 := Matrix.diagonal (fun i : Fin 24 =>
    if CPhysZeroFixedCorrection169Application.localIndex i = 0 then
      (1 : ℝ) else 1 - t);
  let Rh : Mat24 := CPhysOutputHermitianSymmetries134.R h;
  let Kp : Mat24 := fun i j => deriv (fun u : ℝ =>
    (s u • (X * CPhysOutputHermitianSymmetries134.R u)) i j) h;
  let V : Mat24 := (1 / 4 : ℝ) • (1 : Mat24) +
    (p h)⁻¹ • (G.transpose * G) + (h ^ 2)⁻¹ • (1 : Mat24);
  let U : Mat24 := Rh.transpose * Rh - Kp - (1 / 100 : ℝ) • V;
  B557.pev (B557.pget BZB.P_zbg7 (4 + i.val) (4 + j.val)) t = (1600 : ℝ) *
    (((1 - t) ^ 2)⁻¹ •
      (D * (O.transpose * ((8 * t ^ 2 * (1 - t ^ 2) ^ 2 * k ^ 2) • U) * O -
        (4 * (1 - t ^ 2) * k ^ 2 * ρ ^ 2) •
          (t • CPhysZeroFixedCorrection169Application.primeMatrix t -
            CPhysZeroFixedCorrection169Application.evalMatrix t)) * D))
      (![20, 21, 22, 23] i) (![20, 21, 22, 23] j) := by
  sorry

theorem literal_encoded_zero_block_7
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (a b : Fin 8) :
  let ρ : ℝ := 1 + t ^ 2;
  let k : ℝ := 3 * t ^ 4 + 10 * t ^ 2 + 3;
  let h : ℝ := 2 * t / ρ;
  let O : Mat24 := CPhysZeroFixedCorrection169Application.basis;
  let D : Mat24 := Matrix.diagonal (fun i : Fin 24 =>
    if CPhysZeroFixedCorrection169Application.localIndex i = 0 then
      (1 : ℝ) else 1 - t);
  let Rh : Mat24 := CPhysOutputHermitianSymmetries134.R h;
  let Kp : Mat24 := fun i j => deriv (fun u : ℝ =>
    (s u • (X * CPhysOutputHermitianSymmetries134.R u)) i j) h;
  let V : Mat24 := (1 / 4 : ℝ) • (1 : Mat24) +
    (p h)⁻¹ • (G.transpose * G) + (h ^ 2)⁻¹ • (1 : Mat24);
  let U : Mat24 := Rh.transpose * Rh - Kp - (1 / 100 : ℝ) • V;
  let Qp : Mat24 := fun i j => deriv (fun u : ℝ =>
    CPhysZeroFixedCorrection169Application.fixedQ u i j) h;
  let E : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
    CPhysZeroCoupledBlockExpansion578.coupled
      (((99 / 100 : ℝ) * p h) • (1 : Mat24))
      (CPhysZeroFixedCorrection169Application.fixedQ h) (U - Qp);
  let S : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
    CPhysZeroPhysicalScaledCongruence176.block
      ((1 - t)⁻¹ • O) (0 : Mat24) (0 : Mat24) (h • (O * D));
  let c : ℝ := 2 * ρ ^ 2 * (1 + t) ^ 2 * k ^ 2;
  let κ : Fin 8 → Fin (24 + 24) :=
    ![20, 21, 22, 23, 44, 45, 46, 47];
  B557.pev (B557.pget BZB.P_zbg7 a.val b.val) t =
    (1600 : ℝ) * (c • (S.transpose * E * S)) (κ a) (κ b) := by
  intro ρ k h O D Rh Kp V U Qp E S c κ
  have hZ : c • (S.transpose * E * S) =
      CPhysZeroPhysicalScaledCongruence176.block
        ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * k ^ 2) •
          Matrix.diagonal CPhysZeroCertificateBasis163.gammaR)
        ((-4 * ρ * (1 + t) ^ 2 * k ^ 2 / (1 - t)) •
          (CPhysZeroFixedCorrection169Application.evalMatrix t * D))
        ((-4 * ρ * (1 + t) ^ 2 * k ^ 2 / (1 - t)) •
          (CPhysZeroFixedCorrection169Application.evalMatrix t * D)).transpose
        (((1 - t) ^ 2)⁻¹ •
          (D * (O.transpose * ((8 * t ^ 2 * (1 - t ^ 2) ^ 2 * k ^ 2) • U) * O -
            (4 * (1 - t ^ 2) * k ^ 2 * ρ ^ 2) •
              (t • CPhysZeroFixedCorrection169Application.primeMatrix t -
                CPhysZeroFixedCorrection169Application.evalMatrix t)) * D)) :=
    CPhysZeroPhysicalScaledCongruence176.literal_zero_scaled_coupled_matrix t ht0 ht1
  rw [hZ]
  have hκL : ∀ i : Fin 4, κ (Fin.castAdd 4 i) = Fin.castAdd 24 (![20, 21, 22, 23] i) := by
    intro i; fin_cases i <;> rfl
  have hκR : ∀ i : Fin 4, κ (Fin.natAdd 4 i) = Fin.natAdd 24 (![20, 21, 22, 23] i) := by
    intro i; fin_cases i <;> rfl
  refine Fin.addCases (m := 4) (n := 4) (fun i => ?_) (fun i => ?_) a <;>
    refine Fin.addCases (m := 4) (n := 4) (fun j => ?_) (fun j => ?_) b <;>
    simp only [hκL, hκR, CPhysZeroPhysicalScaledCongruence176.block, Fin.addCases_left,
      Fin.addCases_right, Fin.coe_castAdd, Fin.coe_natAdd]
  · fin_cases i <;> fin_cases j
    exacts [eA_0_0 t, eA_0_1 t, eA_0_2 t, eA_0_3 t, eA_1_0 t, eA_1_1 t, eA_1_2 t, eA_1_3 t, eA_2_0 t, eA_2_1 t, eA_2_2 t, eA_2_3 t, eA_3_0 t, eA_3_1 t, eA_3_2 t, eA_3_3 t]
  · fin_cases i <;> fin_cases j
    exacts [eB_0_0 t ht1, eB_0_1 t ht1, eB_0_2 t ht1, eB_0_3 t ht1, eB_1_0 t ht1, eB_1_1 t ht1, eB_1_2 t ht1, eB_1_3 t ht1, eB_2_0 t ht1, eB_2_1 t ht1, eB_2_2 t ht1, eB_2_3 t ht1, eB_3_0 t ht1, eB_3_1 t ht1, eB_3_2 t ht1, eB_3_3 t ht1]
  · rw [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j
    exacts [eBt_0_0 t ht1, eBt_1_0 t ht1, eBt_2_0 t ht1, eBt_3_0 t ht1, eBt_0_1 t ht1, eBt_1_1 t ht1, eBt_2_1 t ht1, eBt_3_1 t ht1, eBt_0_2 t ht1, eBt_1_2 t ht1, eBt_2_2 t ht1, eBt_3_2 t ht1, eBt_0_3 t ht1, eBt_1_3 t ht1, eBt_2_3 t ht1, eBt_3_3 t ht1]
  · exact regionC t ht0 ht1 i j
end CPhysZeroEncodedBlock7Matching180
