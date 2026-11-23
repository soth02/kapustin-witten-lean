import C602LowerFinite
import C602LowerCoefficients
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace C602LowerTransfer
open C602LowerFinite C602LowerCoefficients C602RestrictedActions CPhysZeroCurrentDerivativeClearing168
noncomputable def HM (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := fun i j => CPhysZeroFixedCorrection169Application.evalMatrix t (idx i) (idx j)
noncomputable def HPM (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := fun i j => CPhysZeroFixedCorrection169Application.primeMatrix t (idx i) (idx j)
theorem H_selection (i j : Fin 4) :
  CPhysZeroFixedCorrection169Application.polynomialMatrix (idx i) (idx j) = CPhysZeroCorrectionBlock7PoleDivisibility165.H7 i j := by
  fin_cases i <;> fin_cases j <;> rfl
theorem H_eval_0_0 (t : ℝ) : B557.pev (H256 0 0) t = 256 * HM t 0 0 := by
  unfold HM CPhysZeroFixedCorrection169Application.evalMatrix
  rw [H_selection]
  change B557.pev [161, 347, -5654, 18949, -25613, 9632, 6037, -2693, 920, -4535, 2449] t = 256 * Polynomial.eval t ((Polynomial.C (161/256 : Real) + Polynomial.X * (Polynomial.C (347/256 : Real) + Polynomial.X * (Polynomial.C (-2827/128 : Real) + Polynomial.X * (Polynomial.C (18949/256 : Real) + Polynomial.X * (Polynomial.C (-25613/256 : Real) + Polynomial.X * (Polynomial.C (301/8 : Real) + Polynomial.X * (Polynomial.C (6037/256 : Real) + Polynomial.X * (Polynomial.C (-2693/256 : Real) + Polynomial.X * (Polynomial.C (115/32 : Real) + Polynomial.X * (Polynomial.C (-4535/256 : Real) + Polynomial.X * (Polynomial.C (2449/256 : Real) + Polynomial.X * 0))))))))))))
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem HP_eval_0_0 (t : ℝ) : B557.pev (HP256 0 0) t = 256 * HPM t 0 0 := by
  unfold HPM CPhysZeroFixedCorrection169Application.primeMatrix
  rw [H_selection]
  change B557.pev [347, -11308, 56847, -102452, 48160, 36222, -18851, 7360, -40815, 24490] t = 256 * Polynomial.eval t (((Polynomial.C (161/256 : Real) + Polynomial.X * (Polynomial.C (347/256 : Real) + Polynomial.X * (Polynomial.C (-2827/128 : Real) + Polynomial.X * (Polynomial.C (18949/256 : Real) + Polynomial.X * (Polynomial.C (-25613/256 : Real) + Polynomial.X * (Polynomial.C (301/8 : Real) + Polynomial.X * (Polynomial.C (6037/256 : Real) + Polynomial.X * (Polynomial.C (-2693/256 : Real) + Polynomial.X * (Polynomial.C (115/32 : Real) + Polynomial.X * (Polynomial.C (-4535/256 : Real) + Polynomial.X * (Polynomial.C (2449/256 : Real) + Polynomial.X * 0))))))))))) : Polynomial ℝ).derivative)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem H_eval_0_1 (t : ℝ) : B557.pev (H256 0 1) t = 256 * HM t 0 1 := by
  unfold HM CPhysZeroFixedCorrection169Application.evalMatrix
  rw [H_selection]
  change B557.pev [53, -2374, 10415, -13615, -1804, 19822, -15151, -7101, 16696, -6941] t = 256 * Polynomial.eval t ((Polynomial.C (53/256 : Real) + Polynomial.X * (Polynomial.C (-1187/128 : Real) + Polynomial.X * (Polynomial.C (10415/256 : Real) + Polynomial.X * (Polynomial.C (-13615/256 : Real) + Polynomial.X * (Polynomial.C (-451/64 : Real) + Polynomial.X * (Polynomial.C (9911/128 : Real) + Polynomial.X * (Polynomial.C (-15151/256 : Real) + Polynomial.X * (Polynomial.C (-7101/256 : Real) + Polynomial.X * (Polynomial.C (2087/32 : Real) + Polynomial.X * (Polynomial.C (-6941/256 : Real) + Polynomial.X * 0)))))))))))
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem HP_eval_0_1 (t : ℝ) : B557.pev (HP256 0 1) t = 256 * HPM t 0 1 := by
  unfold HPM CPhysZeroFixedCorrection169Application.primeMatrix
  rw [H_selection]
  change B557.pev [-2374, 20830, -40845, -7216, 99110, -90906, -49707, 133568, -62469] t = 256 * Polynomial.eval t (((Polynomial.C (53/256 : Real) + Polynomial.X * (Polynomial.C (-1187/128 : Real) + Polynomial.X * (Polynomial.C (10415/256 : Real) + Polynomial.X * (Polynomial.C (-13615/256 : Real) + Polynomial.X * (Polynomial.C (-451/64 : Real) + Polynomial.X * (Polynomial.C (9911/128 : Real) + Polynomial.X * (Polynomial.C (-15151/256 : Real) + Polynomial.X * (Polynomial.C (-7101/256 : Real) + Polynomial.X * (Polynomial.C (2087/32 : Real) + Polynomial.X * (Polynomial.C (-6941/256 : Real) + Polynomial.X * 0)))))))))) : Polynomial ℝ).derivative)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem H_eval_0_2 (t : ℝ) : B557.pev (H256 0 2) t = 256 * HM t 0 2 := by
  unfold HM CPhysZeroFixedCorrection169Application.evalMatrix
  rw [H_selection]
  change B557.pev [28, -1282, 6819, -14214, 15674, -15318, 15357, -6451, -2937, 2324] t = 256 * Polynomial.eval t ((Polynomial.C (7/64 : Real) + Polynomial.X * (Polynomial.C (-641/128 : Real) + Polynomial.X * (Polynomial.C (6819/256 : Real) + Polynomial.X * (Polynomial.C (-7107/128 : Real) + Polynomial.X * (Polynomial.C (7837/128 : Real) + Polynomial.X * (Polynomial.C (-7659/128 : Real) + Polynomial.X * (Polynomial.C (15357/256 : Real) + Polynomial.X * (Polynomial.C (-6451/256 : Real) + Polynomial.X * (Polynomial.C (-2937/256 : Real) + Polynomial.X * (Polynomial.C (581/64 : Real) + Polynomial.X * 0)))))))))))
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem HP_eval_0_2 (t : ℝ) : B557.pev (HP256 0 2) t = 256 * HPM t 0 2 := by
  unfold HPM CPhysZeroFixedCorrection169Application.primeMatrix
  rw [H_selection]
  change B557.pev [-1282, 13638, -42642, 62696, -76590, 92142, -45157, -23496, 20916] t = 256 * Polynomial.eval t (((Polynomial.C (7/64 : Real) + Polynomial.X * (Polynomial.C (-641/128 : Real) + Polynomial.X * (Polynomial.C (6819/256 : Real) + Polynomial.X * (Polynomial.C (-7107/128 : Real) + Polynomial.X * (Polynomial.C (7837/128 : Real) + Polynomial.X * (Polynomial.C (-7659/128 : Real) + Polynomial.X * (Polynomial.C (15357/256 : Real) + Polynomial.X * (Polynomial.C (-6451/256 : Real) + Polynomial.X * (Polynomial.C (-2937/256 : Real) + Polynomial.X * (Polynomial.C (581/64 : Real) + Polynomial.X * 0)))))))))) : Polynomial ℝ).derivative)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem H_eval_0_3 (t : ℝ) : B557.pev (H256 0 3) t = 256 * HM t 0 3 := by
  unfold HM CPhysZeroFixedCorrection169Application.evalMatrix
  rw [H_selection]
  change B557.pev [] t = 256 * Polynomial.eval t (0)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem HP_eval_0_3 (t : ℝ) : B557.pev (HP256 0 3) t = 256 * HPM t 0 3 := by
  unfold HPM CPhysZeroFixedCorrection169Application.primeMatrix
  rw [H_selection]
  change B557.pev [] t = 256 * Polynomial.eval t ((0 : Polynomial ℝ).derivative)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem H_eval_1_0 (t : ℝ) : B557.pev (H256 1 0) t = 256 * HM t 1 0 := by
  unfold HM CPhysZeroFixedCorrection169Application.evalMatrix
  rw [H_selection]
  change B557.pev [53, -2374, 10415, -13615, -1804, 19822, -15151, -7101, 16696, -6941] t = 256 * Polynomial.eval t ((Polynomial.C (53/256 : Real) + Polynomial.X * (Polynomial.C (-1187/128 : Real) + Polynomial.X * (Polynomial.C (10415/256 : Real) + Polynomial.X * (Polynomial.C (-13615/256 : Real) + Polynomial.X * (Polynomial.C (-451/64 : Real) + Polynomial.X * (Polynomial.C (9911/128 : Real) + Polynomial.X * (Polynomial.C (-15151/256 : Real) + Polynomial.X * (Polynomial.C (-7101/256 : Real) + Polynomial.X * (Polynomial.C (2087/32 : Real) + Polynomial.X * (Polynomial.C (-6941/256 : Real) + Polynomial.X * 0)))))))))))
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem HP_eval_1_0 (t : ℝ) : B557.pev (HP256 1 0) t = 256 * HPM t 1 0 := by
  unfold HPM CPhysZeroFixedCorrection169Application.primeMatrix
  rw [H_selection]
  change B557.pev [-2374, 20830, -40845, -7216, 99110, -90906, -49707, 133568, -62469] t = 256 * Polynomial.eval t (((Polynomial.C (53/256 : Real) + Polynomial.X * (Polynomial.C (-1187/128 : Real) + Polynomial.X * (Polynomial.C (10415/256 : Real) + Polynomial.X * (Polynomial.C (-13615/256 : Real) + Polynomial.X * (Polynomial.C (-451/64 : Real) + Polynomial.X * (Polynomial.C (9911/128 : Real) + Polynomial.X * (Polynomial.C (-15151/256 : Real) + Polynomial.X * (Polynomial.C (-7101/256 : Real) + Polynomial.X * (Polynomial.C (2087/32 : Real) + Polynomial.X * (Polynomial.C (-6941/256 : Real) + Polynomial.X * 0)))))))))) : Polynomial ℝ).derivative)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem H_eval_1_1 (t : ℝ) : B557.pev (H256 1 1) t = 256 * HM t 1 1 := by
  unfold HM CPhysZeroFixedCorrection169Application.evalMatrix
  rw [H_selection]
  change B557.pev [-175, 1244, -3679, 4480, 7229, -11246, -9896, 9201, 2883] t = 256 * Polynomial.eval t ((Polynomial.C (-175/256 : Real) + Polynomial.X * (Polynomial.C (311/64 : Real) + Polynomial.X * (Polynomial.C (-3679/256 : Real) + Polynomial.X * (Polynomial.C (35/2 : Real) + Polynomial.X * (Polynomial.C (7229/256 : Real) + Polynomial.X * (Polynomial.C (-5623/128 : Real) + Polynomial.X * (Polynomial.C (-1237/32 : Real) + Polynomial.X * (Polynomial.C (9201/256 : Real) + Polynomial.X * (Polynomial.C (2883/256 : Real) + Polynomial.X * 0))))))))))
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem HP_eval_1_1 (t : ℝ) : B557.pev (HP256 1 1) t = 256 * HPM t 1 1 := by
  unfold HPM CPhysZeroFixedCorrection169Application.primeMatrix
  rw [H_selection]
  change B557.pev [1244, -7358, 13440, 28916, -56230, -59376, 64407, 23064] t = 256 * Polynomial.eval t (((Polynomial.C (-175/256 : Real) + Polynomial.X * (Polynomial.C (311/64 : Real) + Polynomial.X * (Polynomial.C (-3679/256 : Real) + Polynomial.X * (Polynomial.C (35/2 : Real) + Polynomial.X * (Polynomial.C (7229/256 : Real) + Polynomial.X * (Polynomial.C (-5623/128 : Real) + Polynomial.X * (Polynomial.C (-1237/32 : Real) + Polynomial.X * (Polynomial.C (9201/256 : Real) + Polynomial.X * (Polynomial.C (2883/256 : Real) + Polynomial.X * 0))))))))) : Polynomial ℝ).derivative)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem H_eval_1_2 (t : ℝ) : B557.pev (H256 1 2) t = 256 * HM t 1 2 := by
  unfold HM CPhysZeroFixedCorrection169Application.evalMatrix
  rw [H_selection]
  change B557.pev [-164, 575, 1579, -3270, -2975, 10593, -5524, -6213, 5607] t = 256 * Polynomial.eval t ((Polynomial.C (-41/64 : Real) + Polynomial.X * (Polynomial.C (575/256 : Real) + Polynomial.X * (Polynomial.C (1579/256 : Real) + Polynomial.X * (Polynomial.C (-1635/128 : Real) + Polynomial.X * (Polynomial.C (-2975/256 : Real) + Polynomial.X * (Polynomial.C (10593/256 : Real) + Polynomial.X * (Polynomial.C (-1381/64 : Real) + Polynomial.X * (Polynomial.C (-6213/256 : Real) + Polynomial.X * (Polynomial.C (5607/256 : Real) + Polynomial.X * 0))))))))))
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem HP_eval_1_2 (t : ℝ) : B557.pev (HP256 1 2) t = 256 * HPM t 1 2 := by
  unfold HPM CPhysZeroFixedCorrection169Application.primeMatrix
  rw [H_selection]
  change B557.pev [575, 3158, -9810, -11900, 52965, -33144, -43491, 44856] t = 256 * Polynomial.eval t (((Polynomial.C (-41/64 : Real) + Polynomial.X * (Polynomial.C (575/256 : Real) + Polynomial.X * (Polynomial.C (1579/256 : Real) + Polynomial.X * (Polynomial.C (-1635/128 : Real) + Polynomial.X * (Polynomial.C (-2975/256 : Real) + Polynomial.X * (Polynomial.C (10593/256 : Real) + Polynomial.X * (Polynomial.C (-1381/64 : Real) + Polynomial.X * (Polynomial.C (-6213/256 : Real) + Polynomial.X * (Polynomial.C (5607/256 : Real) + Polynomial.X * 0))))))))) : Polynomial ℝ).derivative)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem H_eval_1_3 (t : ℝ) : B557.pev (H256 1 3) t = 256 * HM t 1 3 := by
  unfold HM CPhysZeroFixedCorrection169Application.evalMatrix
  rw [H_selection]
  change B557.pev [] t = 256 * Polynomial.eval t (0)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem HP_eval_1_3 (t : ℝ) : B557.pev (HP256 1 3) t = 256 * HPM t 1 3 := by
  unfold HPM CPhysZeroFixedCorrection169Application.primeMatrix
  rw [H_selection]
  change B557.pev [] t = 256 * Polynomial.eval t ((0 : Polynomial ℝ).derivative)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem H_eval_2_0 (t : ℝ) : B557.pev (H256 2 0) t = 256 * HM t 2 0 := by
  unfold HM CPhysZeroFixedCorrection169Application.evalMatrix
  rw [H_selection]
  change B557.pev [28, -1282, 6819, -14214, 15674, -15318, 15357, -6451, -2937, 2324] t = 256 * Polynomial.eval t ((Polynomial.C (7/64 : Real) + Polynomial.X * (Polynomial.C (-641/128 : Real) + Polynomial.X * (Polynomial.C (6819/256 : Real) + Polynomial.X * (Polynomial.C (-7107/128 : Real) + Polynomial.X * (Polynomial.C (7837/128 : Real) + Polynomial.X * (Polynomial.C (-7659/128 : Real) + Polynomial.X * (Polynomial.C (15357/256 : Real) + Polynomial.X * (Polynomial.C (-6451/256 : Real) + Polynomial.X * (Polynomial.C (-2937/256 : Real) + Polynomial.X * (Polynomial.C (581/64 : Real) + Polynomial.X * 0)))))))))))
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem HP_eval_2_0 (t : ℝ) : B557.pev (HP256 2 0) t = 256 * HPM t 2 0 := by
  unfold HPM CPhysZeroFixedCorrection169Application.primeMatrix
  rw [H_selection]
  change B557.pev [-1282, 13638, -42642, 62696, -76590, 92142, -45157, -23496, 20916] t = 256 * Polynomial.eval t (((Polynomial.C (7/64 : Real) + Polynomial.X * (Polynomial.C (-641/128 : Real) + Polynomial.X * (Polynomial.C (6819/256 : Real) + Polynomial.X * (Polynomial.C (-7107/128 : Real) + Polynomial.X * (Polynomial.C (7837/128 : Real) + Polynomial.X * (Polynomial.C (-7659/128 : Real) + Polynomial.X * (Polynomial.C (15357/256 : Real) + Polynomial.X * (Polynomial.C (-6451/256 : Real) + Polynomial.X * (Polynomial.C (-2937/256 : Real) + Polynomial.X * (Polynomial.C (581/64 : Real) + Polynomial.X * 0)))))))))) : Polynomial ℝ).derivative)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem H_eval_2_1 (t : ℝ) : B557.pev (H256 2 1) t = 256 * HM t 2 1 := by
  unfold HM CPhysZeroFixedCorrection169Application.evalMatrix
  rw [H_selection]
  change B557.pev [-164, 575, 1579, -3270, -2975, 10593, -5524, -6213, 5607] t = 256 * Polynomial.eval t ((Polynomial.C (-41/64 : Real) + Polynomial.X * (Polynomial.C (575/256 : Real) + Polynomial.X * (Polynomial.C (1579/256 : Real) + Polynomial.X * (Polynomial.C (-1635/128 : Real) + Polynomial.X * (Polynomial.C (-2975/256 : Real) + Polynomial.X * (Polynomial.C (10593/256 : Real) + Polynomial.X * (Polynomial.C (-1381/64 : Real) + Polynomial.X * (Polynomial.C (-6213/256 : Real) + Polynomial.X * (Polynomial.C (5607/256 : Real) + Polynomial.X * 0))))))))))
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem HP_eval_2_1 (t : ℝ) : B557.pev (HP256 2 1) t = 256 * HPM t 2 1 := by
  unfold HPM CPhysZeroFixedCorrection169Application.primeMatrix
  rw [H_selection]
  change B557.pev [575, 3158, -9810, -11900, 52965, -33144, -43491, 44856] t = 256 * Polynomial.eval t (((Polynomial.C (-41/64 : Real) + Polynomial.X * (Polynomial.C (575/256 : Real) + Polynomial.X * (Polynomial.C (1579/256 : Real) + Polynomial.X * (Polynomial.C (-1635/128 : Real) + Polynomial.X * (Polynomial.C (-2975/256 : Real) + Polynomial.X * (Polynomial.C (10593/256 : Real) + Polynomial.X * (Polynomial.C (-1381/64 : Real) + Polynomial.X * (Polynomial.C (-6213/256 : Real) + Polynomial.X * (Polynomial.C (5607/256 : Real) + Polynomial.X * 0))))))))) : Polynomial ℝ).derivative)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem H_eval_2_2 (t : ℝ) : B557.pev (H256 2 2) t = 256 * HM t 2 2 := by
  unfold HM CPhysZeroFixedCorrection169Application.evalMatrix
  rw [H_selection]
  change B557.pev [-11, 289, -28, -3768, 5900, -2652, 5554, -11911, 6562] t = 256 * Polynomial.eval t ((Polynomial.C (-11/256 : Real) + Polynomial.X * (Polynomial.C (289/256 : Real) + Polynomial.X * (Polynomial.C (-7/64 : Real) + Polynomial.X * (Polynomial.C (-471/32 : Real) + Polynomial.X * (Polynomial.C (1475/64 : Real) + Polynomial.X * (Polynomial.C (-663/64 : Real) + Polynomial.X * (Polynomial.C (2777/128 : Real) + Polynomial.X * (Polynomial.C (-11911/256 : Real) + Polynomial.X * (Polynomial.C (3281/128 : Real) + Polynomial.X * 0))))))))))
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem HP_eval_2_2 (t : ℝ) : B557.pev (HP256 2 2) t = 256 * HPM t 2 2 := by
  unfold HPM CPhysZeroFixedCorrection169Application.primeMatrix
  rw [H_selection]
  change B557.pev [289, -56, -11304, 23600, -13260, 33324, -83377, 52496] t = 256 * Polynomial.eval t (((Polynomial.C (-11/256 : Real) + Polynomial.X * (Polynomial.C (289/256 : Real) + Polynomial.X * (Polynomial.C (-7/64 : Real) + Polynomial.X * (Polynomial.C (-471/32 : Real) + Polynomial.X * (Polynomial.C (1475/64 : Real) + Polynomial.X * (Polynomial.C (-663/64 : Real) + Polynomial.X * (Polynomial.C (2777/128 : Real) + Polynomial.X * (Polynomial.C (-11911/256 : Real) + Polynomial.X * (Polynomial.C (3281/128 : Real) + Polynomial.X * 0))))))))) : Polynomial ℝ).derivative)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem H_eval_2_3 (t : ℝ) : B557.pev (H256 2 3) t = 256 * HM t 2 3 := by
  unfold HM CPhysZeroFixedCorrection169Application.evalMatrix
  rw [H_selection]
  change B557.pev [] t = 256 * Polynomial.eval t (0)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem HP_eval_2_3 (t : ℝ) : B557.pev (HP256 2 3) t = 256 * HPM t 2 3 := by
  unfold HPM CPhysZeroFixedCorrection169Application.primeMatrix
  rw [H_selection]
  change B557.pev [] t = 256 * Polynomial.eval t ((0 : Polynomial ℝ).derivative)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem H_eval_3_0 (t : ℝ) : B557.pev (H256 3 0) t = 256 * HM t 3 0 := by
  unfold HM CPhysZeroFixedCorrection169Application.evalMatrix
  rw [H_selection]
  change B557.pev [] t = 256 * Polynomial.eval t (0)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem HP_eval_3_0 (t : ℝ) : B557.pev (HP256 3 0) t = 256 * HPM t 3 0 := by
  unfold HPM CPhysZeroFixedCorrection169Application.primeMatrix
  rw [H_selection]
  change B557.pev [] t = 256 * Polynomial.eval t ((0 : Polynomial ℝ).derivative)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem H_eval_3_1 (t : ℝ) : B557.pev (H256 3 1) t = 256 * HM t 3 1 := by
  unfold HM CPhysZeroFixedCorrection169Application.evalMatrix
  rw [H_selection]
  change B557.pev [] t = 256 * Polynomial.eval t (0)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem HP_eval_3_1 (t : ℝ) : B557.pev (HP256 3 1) t = 256 * HPM t 3 1 := by
  unfold HPM CPhysZeroFixedCorrection169Application.primeMatrix
  rw [H_selection]
  change B557.pev [] t = 256 * Polynomial.eval t ((0 : Polynomial ℝ).derivative)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem H_eval_3_2 (t : ℝ) : B557.pev (H256 3 2) t = 256 * HM t 3 2 := by
  unfold HM CPhysZeroFixedCorrection169Application.evalMatrix
  rw [H_selection]
  change B557.pev [] t = 256 * Polynomial.eval t (0)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem HP_eval_3_2 (t : ℝ) : B557.pev (HP256 3 2) t = 256 * HPM t 3 2 := by
  unfold HPM CPhysZeroFixedCorrection169Application.primeMatrix
  rw [H_selection]
  change B557.pev [] t = 256 * Polynomial.eval t ((0 : Polynomial ℝ).derivative)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem H_eval_3_3 (t : ℝ) : B557.pev (H256 3 3) t = 256 * HM t 3 3 := by
  unfold HM CPhysZeroFixedCorrection169Application.evalMatrix
  rw [H_selection]
  change B557.pev [259, -616, 295, 220, -257, -494, -352, 109, 773] t = 256 * Polynomial.eval t ((Polynomial.C (259/256 : Real) + Polynomial.X * (Polynomial.C (-77/32 : Real) + Polynomial.X * (Polynomial.C (295/256 : Real) + Polynomial.X * (Polynomial.C (55/64 : Real) + Polynomial.X * (Polynomial.C (-257/256 : Real) + Polynomial.X * (Polynomial.C (-247/128 : Real) + Polynomial.X * (Polynomial.C (-11/8 : Real) + Polynomial.X * (Polynomial.C (109/256 : Real) + Polynomial.X * (Polynomial.C (773/256 : Real) + Polynomial.X * 0))))))))))
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem HP_eval_3_3 (t : ℝ) : B557.pev (HP256 3 3) t = 256 * HPM t 3 3 := by
  unfold HPM CPhysZeroFixedCorrection169Application.primeMatrix
  rw [H_selection]
  change B557.pev [-616, 590, 660, -1028, -2470, -2112, 763, 6184] t = 256 * Polynomial.eval t (((Polynomial.C (259/256 : Real) + Polynomial.X * (Polynomial.C (-77/32 : Real) + Polynomial.X * (Polynomial.C (295/256 : Real) + Polynomial.X * (Polynomial.C (55/64 : Real) + Polynomial.X * (Polynomial.C (-257/256 : Real) + Polynomial.X * (Polynomial.C (-247/128 : Real) + Polynomial.X * (Polynomial.C (-11/8 : Real) + Polynomial.X * (Polynomial.C (109/256 : Real) + Polynomial.X * (Polynomial.C (773/256 : Real) + Polynomial.X * 0))))))))) : Polynomial ℝ).derivative)
  simp only [B557.pev_cons, B557.pev_nil, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
  ring
theorem H_eval (t : ℝ) : evalMat H256 t = (256 : ℝ) • HM t := by
  ext i j
  fin_cases i <;> fin_cases j
  exacts [H_eval_0_0 t, H_eval_0_1 t, H_eval_0_2 t, H_eval_0_3 t, H_eval_1_0 t, H_eval_1_1 t, H_eval_1_2 t, H_eval_1_3 t, H_eval_2_0 t, H_eval_2_1 t, H_eval_2_2 t, H_eval_2_3 t, H_eval_3_0 t, H_eval_3_1 t, H_eval_3_2 t, H_eval_3_3 t]
theorem HP_eval (t : ℝ) : evalMat HP256 t = (256 : ℝ) • HPM t := by
  ext i j
  fin_cases i <;> fin_cases j
  exacts [HP_eval_0_0 t, HP_eval_0_1 t, HP_eval_0_2 t, HP_eval_0_3 t, HP_eval_1_0 t, HP_eval_1_1 t, HP_eval_1_2 t, HP_eval_1_3 t, HP_eval_2_0 t, HP_eval_2_1 t, HP_eval_2_2 t, HP_eval_2_3 t, HP_eval_3_0 t, HP_eval_3_1 t, HP_eval_3_2 t, HP_eval_3_3 t]
noncomputable def clearedU (t : ℝ) : Mat24 :=
  (2 : ℝ) • ((numerator t).transpose * numerator t) - (1-t^2) •
    ((2*t*(1+t^2)*(3*t^4+10*t^2+3)) • (X * numeratorp t) -
     ((2+6*t^2)*(3*t^4+10*t^2+3)+2*t*(1+t^2)*(12*t^3+20*t)) • (X * numerator t)) -
  ((1/100 : ℝ)*(2*t^2*(1-t^2)^2*(3*t^4+10*t^2+3)^2+
      2*(1-t^2)^2*(3*t^4+10*t^2+3)^2*(1+t^2)^2)) • (1 : Mat24) -
  ((8/100 : ℝ)*t^2*(3*t^4+10*t^2+3)^2*(1+t^2)^2) • (G.transpose*G)
noncomputable def core (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  CR.transpose * clearedU t * CR -
  (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) • (t • HPM t - HM t)
theorem Num_actual (t : ℝ) : evalMat Num t = (25600 : ℝ) • core t := by
  have hN : evalMat (pmm NC.transpose NC) t =
      ((2 : ℝ) • (numerator t * CR)).transpose * ((2 : ℝ) • (numerator t * CR)) := by
    rw [eval_pmm]; change (evalMat NC t).transpose * evalMat NC t = _
    rw [NC_actual]
  have hCX : evalMat (pmm (pc CI).transpose XC) t =
      CR.transpose * (X * ((2 : ℝ) • (numerator t * CR))) := by
    rw [eval_pmm, XC_actual]
    change (evalMat (pc CI) t).transpose * (X * ((2 : ℝ) • (numerator t * CR))) = CR.transpose * (X * ((2 : ℝ) • (numerator t * CR)))
    rw [eval_pc, ← CR_cast]
  have hCXP : evalMat (pmm (pc CI).transpose XPC) t =
      CR.transpose * (X * ((2 : ℝ) • (numeratorp t * CR))) := by
    rw [eval_pmm, XPC_actual]
    change (evalMat (pc CI) t).transpose * (X * ((2 : ℝ) • (numeratorp t * CR))) = CR.transpose * (X * ((2 : ℝ) • (numeratorp t * CR)))
    rw [eval_pc, ← CR_cast]
  have hC : evalMat (pmm (pc CI).transpose (pc CI)) t = CR.transpose * CR := by
    rw [eval_pmm]; change (evalMat (pc CI) t).transpose * evalMat (pc CI) t = _
    rw [eval_pc, ← CR_cast]
  have hGc : AR A9 = (2 : ℝ) • (G * CR) := by
    rw [action9_R, smul_smul]; norm_num
  have hG : evalMat (pmm (pc A9).transpose (pc A9)) t =
      ((2 : ℝ) • (G * CR)).transpose * ((2 : ℝ) • (G * CR)) := by
    rw [eval_pmm]; change (evalMat (pc A9) t).transpose * evalMat (pc A9) t = _
    rw [eval_pc]; change (AR A9).transpose * AR A9 = _
    rw [hGc]
  have hH := H_eval t
  have hHP := HP_eval t
  ext i j
  change B557.pev (Num i j) t = _
  simp only [Num, B557.pev_psub, B557.pev_psc, B557.pev_pmul]
  change 12800 * evalMat (pmm NC.transpose NC) t i j -
    12800 * (B557.pev bP t * (B557.pev dP t * evalMat (pmm (pc CI).transpose XPC) t i j - B557.pev dpP t * evalMat (pmm (pc CI).transpose XC) t i j)) -
    256 * (B557.pev potP t * evalMat (pmm (pc CI).transpose (pc CI)) t i j) -
    512 * (B557.pev gP t * evalMat (pmm (pc A9).transpose (pc A9)) t i j) -
    400 * (B557.pev hP t * (B557.pev [0,1] t * evalMat HP256 t i j - evalMat H256 t i j)) = _
  rw [hN, hCX, hCXP, hC, hG, hH, hHP]
  simp only [bP, dP, dpP, potP, gP, hP, B557.pev_cons, B557.pev_nil,
    core, clearedU, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.mul_assoc,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring
noncomputable def dR (t : ℝ) (i : Fin 4) : ℝ := if i = 0 then 1 else 1-t
theorem dEntry_eval (t : ℝ) (i : Fin 4) : B557.pev (dEntry i) t = dR t i := by
  unfold dEntry dR; split_ifs <;> simp <;> ring
theorem scalar_transfer (t : ℝ) (ht1 : t < 1) (i j : Fin 4) :
  B557.pev (B557.pget BZB.P_zbg7 (4+i.val) (4+j.val)) t =
  (1600 : ℝ) * (((1-t)^2)⁻¹ * (dR t i * core t i j * dR t j)) := by
  have h := cleared_evaluation t i j
  rw [dEntry_eval, dEntry_eval, Num_actual] at h
  simp only [Matrix.smul_apply, smul_eq_mul] at h
  have hn : 1-t ≠ 0 := by linarith
  field_simp [hn]
  linear_combination h / 16
end C602LowerTransfer
