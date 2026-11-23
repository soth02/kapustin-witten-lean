import CPhysData
import Mathlib.Algebra.Polynomial.Roots
set_option autoImplicit false
open scoped Matrix
namespace CPhysZeroCorrectionBlock7PoleDivisibility165
noncomputable def H7 : Matrix (Fin 4) (Fin 4) (Polynomial Real) :=
  ![![(Polynomial.C (161/256 : Real) + Polynomial.X * (Polynomial.C (347/256 : Real) + Polynomial.X * (Polynomial.C (-2827/128 : Real) + Polynomial.X * (Polynomial.C (18949/256 : Real) + Polynomial.X * (Polynomial.C (-25613/256 : Real) + Polynomial.X * (Polynomial.C (301/8 : Real) + Polynomial.X * (Polynomial.C (6037/256 : Real) + Polynomial.X * (Polynomial.C (-2693/256 : Real) + Polynomial.X * (Polynomial.C (115/32 : Real) + Polynomial.X * (Polynomial.C (-4535/256 : Real) + Polynomial.X * (Polynomial.C (2449/256 : Real) + Polynomial.X * 0))))))))))), (Polynomial.C (53/256 : Real) + Polynomial.X * (Polynomial.C (-1187/128 : Real) + Polynomial.X * (Polynomial.C (10415/256 : Real) + Polynomial.X * (Polynomial.C (-13615/256 : Real) + Polynomial.X * (Polynomial.C (-451/64 : Real) + Polynomial.X * (Polynomial.C (9911/128 : Real) + Polynomial.X * (Polynomial.C (-15151/256 : Real) + Polynomial.X * (Polynomial.C (-7101/256 : Real) + Polynomial.X * (Polynomial.C (2087/32 : Real) + Polynomial.X * (Polynomial.C (-6941/256 : Real) + Polynomial.X * 0)))))))))), (Polynomial.C (7/64 : Real) + Polynomial.X * (Polynomial.C (-641/128 : Real) + Polynomial.X * (Polynomial.C (6819/256 : Real) + Polynomial.X * (Polynomial.C (-7107/128 : Real) + Polynomial.X * (Polynomial.C (7837/128 : Real) + Polynomial.X * (Polynomial.C (-7659/128 : Real) + Polynomial.X * (Polynomial.C (15357/256 : Real) + Polynomial.X * (Polynomial.C (-6451/256 : Real) + Polynomial.X * (Polynomial.C (-2937/256 : Real) + Polynomial.X * (Polynomial.C (581/64 : Real) + Polynomial.X * 0)))))))))), 0],
      ![(Polynomial.C (53/256 : Real) + Polynomial.X * (Polynomial.C (-1187/128 : Real) + Polynomial.X * (Polynomial.C (10415/256 : Real) + Polynomial.X * (Polynomial.C (-13615/256 : Real) + Polynomial.X * (Polynomial.C (-451/64 : Real) + Polynomial.X * (Polynomial.C (9911/128 : Real) + Polynomial.X * (Polynomial.C (-15151/256 : Real) + Polynomial.X * (Polynomial.C (-7101/256 : Real) + Polynomial.X * (Polynomial.C (2087/32 : Real) + Polynomial.X * (Polynomial.C (-6941/256 : Real) + Polynomial.X * 0)))))))))), (Polynomial.C (-175/256 : Real) + Polynomial.X * (Polynomial.C (311/64 : Real) + Polynomial.X * (Polynomial.C (-3679/256 : Real) + Polynomial.X * (Polynomial.C (35/2 : Real) + Polynomial.X * (Polynomial.C (7229/256 : Real) + Polynomial.X * (Polynomial.C (-5623/128 : Real) + Polynomial.X * (Polynomial.C (-1237/32 : Real) + Polynomial.X * (Polynomial.C (9201/256 : Real) + Polynomial.X * (Polynomial.C (2883/256 : Real) + Polynomial.X * 0))))))))), (Polynomial.C (-41/64 : Real) + Polynomial.X * (Polynomial.C (575/256 : Real) + Polynomial.X * (Polynomial.C (1579/256 : Real) + Polynomial.X * (Polynomial.C (-1635/128 : Real) + Polynomial.X * (Polynomial.C (-2975/256 : Real) + Polynomial.X * (Polynomial.C (10593/256 : Real) + Polynomial.X * (Polynomial.C (-1381/64 : Real) + Polynomial.X * (Polynomial.C (-6213/256 : Real) + Polynomial.X * (Polynomial.C (5607/256 : Real) + Polynomial.X * 0))))))))), 0],
      ![(Polynomial.C (7/64 : Real) + Polynomial.X * (Polynomial.C (-641/128 : Real) + Polynomial.X * (Polynomial.C (6819/256 : Real) + Polynomial.X * (Polynomial.C (-7107/128 : Real) + Polynomial.X * (Polynomial.C (7837/128 : Real) + Polynomial.X * (Polynomial.C (-7659/128 : Real) + Polynomial.X * (Polynomial.C (15357/256 : Real) + Polynomial.X * (Polynomial.C (-6451/256 : Real) + Polynomial.X * (Polynomial.C (-2937/256 : Real) + Polynomial.X * (Polynomial.C (581/64 : Real) + Polynomial.X * 0)))))))))), (Polynomial.C (-41/64 : Real) + Polynomial.X * (Polynomial.C (575/256 : Real) + Polynomial.X * (Polynomial.C (1579/256 : Real) + Polynomial.X * (Polynomial.C (-1635/128 : Real) + Polynomial.X * (Polynomial.C (-2975/256 : Real) + Polynomial.X * (Polynomial.C (10593/256 : Real) + Polynomial.X * (Polynomial.C (-1381/64 : Real) + Polynomial.X * (Polynomial.C (-6213/256 : Real) + Polynomial.X * (Polynomial.C (5607/256 : Real) + Polynomial.X * 0))))))))), (Polynomial.C (-11/256 : Real) + Polynomial.X * (Polynomial.C (289/256 : Real) + Polynomial.X * (Polynomial.C (-7/64 : Real) + Polynomial.X * (Polynomial.C (-471/32 : Real) + Polynomial.X * (Polynomial.C (1475/64 : Real) + Polynomial.X * (Polynomial.C (-663/64 : Real) + Polynomial.X * (Polynomial.C (2777/128 : Real) + Polynomial.X * (Polynomial.C (-11911/256 : Real) + Polynomial.X * (Polynomial.C (3281/128 : Real) + Polynomial.X * 0))))))))), 0],
      ![0, 0, 0, (Polynomial.C (259/256 : Real) + Polynomial.X * (Polynomial.C (-77/32 : Real) + Polynomial.X * (Polynomial.C (295/256 : Real) + Polynomial.X * (Polynomial.C (55/64 : Real) + Polynomial.X * (Polynomial.C (-257/256 : Real) + Polynomial.X * (Polynomial.C (-247/128 : Real) + Polynomial.X * (Polynomial.C (-11/8 : Real) + Polynomial.X * (Polynomial.C (109/256 : Real) + Polynomial.X * (Polynomial.C (773/256 : Real) + Polynomial.X * 0)))))))))]]

noncomputable def p00 : Polynomial Real := (Polynomial.C (161/256 : Real) + Polynomial.X * (Polynomial.C (347/256 : Real) + Polynomial.X * (Polynomial.C (-2827/128 : Real) + Polynomial.X * (Polynomial.C (18949/256 : Real) + Polynomial.X * (Polynomial.C (-25613/256 : Real) + Polynomial.X * (Polynomial.C (301/8 : Real) + Polynomial.X * (Polynomial.C (6037/256 : Real) + Polynomial.X * (Polynomial.C (-2693/256 : Real) + Polynomial.X * (Polynomial.C (115/32 : Real) + Polynomial.X * (Polynomial.C (-4535/256 : Real) + Polynomial.X * (Polynomial.C (2449/256 : Real) + Polynomial.X * 0)))))))))))
noncomputable def q00 : Polynomial Real := (Polynomial.C (161/256 : Real) + Polynomial.X * (Polynomial.C (669/256 : Real) + Polynomial.X * (Polynomial.C (-4477/256 : Real) + Polynomial.X * (Polynomial.C (4663/128 : Real) + Polynomial.X * (Polynomial.C (-621/64 : Real) + Polynomial.X * (Polynomial.C (-2331/128 : Real) + Polynomial.X * (Polynomial.C (-803/256 : Real) + Polynomial.X * (Polynomial.C (363/256 : Real) + Polynomial.X * (Polynomial.C (2449/256 : Real) + Polynomial.X * 0)))))))))
theorem H7_00 : H7 0 0 = p00 := by rfl
theorem factor_00 : p00 = (Polynomial.X - 1)^2 * q00 := by
  apply Polynomial.funext
  intro t
  simp only [p00, q00, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow]
  ring
theorem dvd_00 : (Polynomial.X - 1 : Polynomial Real)^2 ∣ p00 :=
  ⟨q00, factor_00⟩
noncomputable def p01 : Polynomial Real := (Polynomial.C (53/256 : Real) + Polynomial.X * (Polynomial.C (-1187/128 : Real) + Polynomial.X * (Polynomial.C (10415/256 : Real) + Polynomial.X * (Polynomial.C (-13615/256 : Real) + Polynomial.X * (Polynomial.C (-451/64 : Real) + Polynomial.X * (Polynomial.C (9911/128 : Real) + Polynomial.X * (Polynomial.C (-15151/256 : Real) + Polynomial.X * (Polynomial.C (-7101/256 : Real) + Polynomial.X * (Polynomial.C (2087/32 : Real) + Polynomial.X * (Polynomial.C (-6941/256 : Real) + Polynomial.X * 0))))))))))
noncomputable def q01 : Polynomial Real := (Polynomial.C (-53/256 : Real) + Polynomial.X * (Polynomial.C (2321/256 : Real) + Polynomial.X * (Polynomial.C (-4047/128 : Real) + Polynomial.X * (Polynomial.C (5521/256 : Real) + Polynomial.X * (Polynomial.C (7325/256 : Real) + Polynomial.X * (Polynomial.C (-12497/256 : Real) + Polynomial.X * (Polynomial.C (1327/128 : Real) + Polynomial.X * (Polynomial.C (9755/256 : Real) + Polynomial.X * (Polynomial.C (-6941/256 : Real) + Polynomial.X * 0)))))))))
theorem H7_01 : H7 0 1 = p01 := by rfl
theorem factor_01 : p01 = (Polynomial.X - 1) * q01 := by
  apply Polynomial.funext
  intro t
  simp only [p01, q01, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow]
  ring
theorem dvd_01 : (Polynomial.X - 1 : Polynomial Real) ∣ p01 :=
  ⟨q01, factor_01⟩
noncomputable def p02 : Polynomial Real := (Polynomial.C (7/64 : Real) + Polynomial.X * (Polynomial.C (-641/128 : Real) + Polynomial.X * (Polynomial.C (6819/256 : Real) + Polynomial.X * (Polynomial.C (-7107/128 : Real) + Polynomial.X * (Polynomial.C (7837/128 : Real) + Polynomial.X * (Polynomial.C (-7659/128 : Real) + Polynomial.X * (Polynomial.C (15357/256 : Real) + Polynomial.X * (Polynomial.C (-6451/256 : Real) + Polynomial.X * (Polynomial.C (-2937/256 : Real) + Polynomial.X * (Polynomial.C (581/64 : Real) + Polynomial.X * 0))))))))))
noncomputable def q02 : Polynomial Real := (Polynomial.C (-7/64 : Real) + Polynomial.X * (Polynomial.C (627/128 : Real) + Polynomial.X * (Polynomial.C (-5565/256 : Real) + Polynomial.X * (Polynomial.C (8649/256 : Real) + Polynomial.X * (Polynomial.C (-7025/256 : Real) + Polynomial.X * (Polynomial.C (8293/256 : Real) + Polynomial.X * (Polynomial.C (-883/32 : Real) + Polynomial.X * (Polynomial.C (-613/256 : Real) + Polynomial.X * (Polynomial.C (581/64 : Real) + Polynomial.X * 0)))))))))
theorem H7_02 : H7 0 2 = p02 := by rfl
theorem factor_02 : p02 = (Polynomial.X - 1) * q02 := by
  apply Polynomial.funext
  intro t
  simp only [p02, q02, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow]
  ring
theorem dvd_02 : (Polynomial.X - 1 : Polynomial Real) ∣ p02 :=
  ⟨q02, factor_02⟩
theorem H7_03 : H7 0 3 = 0 := by rfl
theorem H7_10 : H7 1 0 = p01 := by rfl
theorem H7_20 : H7 2 0 = p02 := by rfl
theorem H7_30 : H7 3 0 = 0 := by rfl
theorem H7_symmetric : H7.transpose = H7 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl
theorem H7_row : ∀ i : Fin 4, i ≠ 0 → (Polynomial.X - 1 : Polynomial Real) ∣ H7 0 i := by
  intro i hi
  fin_cases i
  · exact (hi rfl).elim
  · change (Polynomial.X - 1 : Polynomial Real) ∣ H7 0 1
    rw [H7_01]; exact dvd_01
  · change (Polynomial.X - 1 : Polynomial Real) ∣ H7 0 2
    rw [H7_02]; exact dvd_02
  · change (Polynomial.X - 1 : Polynomial Real) ∣ H7 0 3
    rw [H7_03]; exact dvd_zero _
theorem H7_col : ∀ i : Fin 4, i ≠ 0 → (Polynomial.X - 1 : Polynomial Real) ∣ H7 i 0 := by
  intro i hi
  fin_cases i
  · exact (hi rfl).elim
  · change (Polynomial.X - 1 : Polynomial Real) ∣ H7 1 0
    rw [H7_10]; exact dvd_01
  · change (Polynomial.X - 1 : Polynomial Real) ∣ H7 2 0
    rw [H7_20]; exact dvd_02
  · change (Polynomial.X - 1 : Polynomial Real) ∣ H7 3 0
    rw [H7_30]; exact dvd_zero _
theorem literal_H7_pole_divisibility :
    let H : Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
      ![![(Polynomial.C (161/256 : ℝ) + Polynomial.X * (Polynomial.C (347/256 : ℝ) + Polynomial.X * (Polynomial.C (-2827/128 : ℝ) + Polynomial.X * (Polynomial.C (18949/256 : ℝ) + Polynomial.X * (Polynomial.C (-25613/256 : ℝ) + Polynomial.X * (Polynomial.C (301/8 : ℝ) + Polynomial.X * (Polynomial.C (6037/256 : ℝ) + Polynomial.X * (Polynomial.C (-2693/256 : ℝ) + Polynomial.X * (Polynomial.C (115/32 : ℝ) + Polynomial.X * (Polynomial.C (-4535/256 : ℝ) + Polynomial.X * (Polynomial.C (2449/256 : ℝ) + Polynomial.X * 0))))))))))), (Polynomial.C (53/256 : ℝ) + Polynomial.X * (Polynomial.C (-1187/128 : ℝ) + Polynomial.X * (Polynomial.C (10415/256 : ℝ) + Polynomial.X * (Polynomial.C (-13615/256 : ℝ) + Polynomial.X * (Polynomial.C (-451/64 : ℝ) + Polynomial.X * (Polynomial.C (9911/128 : ℝ) + Polynomial.X * (Polynomial.C (-15151/256 : ℝ) + Polynomial.X * (Polynomial.C (-7101/256 : ℝ) + Polynomial.X * (Polynomial.C (2087/32 : ℝ) + Polynomial.X * (Polynomial.C (-6941/256 : ℝ) + Polynomial.X * 0)))))))))), (Polynomial.C (7/64 : ℝ) + Polynomial.X * (Polynomial.C (-641/128 : ℝ) + Polynomial.X * (Polynomial.C (6819/256 : ℝ) + Polynomial.X * (Polynomial.C (-7107/128 : ℝ) + Polynomial.X * (Polynomial.C (7837/128 : ℝ) + Polynomial.X * (Polynomial.C (-7659/128 : ℝ) + Polynomial.X * (Polynomial.C (15357/256 : ℝ) + Polynomial.X * (Polynomial.C (-6451/256 : ℝ) + Polynomial.X * (Polynomial.C (-2937/256 : ℝ) + Polynomial.X * (Polynomial.C (581/64 : ℝ) + Polynomial.X * 0)))))))))), 0],
      ![(Polynomial.C (53/256 : ℝ) + Polynomial.X * (Polynomial.C (-1187/128 : ℝ) + Polynomial.X * (Polynomial.C (10415/256 : ℝ) + Polynomial.X * (Polynomial.C (-13615/256 : ℝ) + Polynomial.X * (Polynomial.C (-451/64 : ℝ) + Polynomial.X * (Polynomial.C (9911/128 : ℝ) + Polynomial.X * (Polynomial.C (-15151/256 : ℝ) + Polynomial.X * (Polynomial.C (-7101/256 : ℝ) + Polynomial.X * (Polynomial.C (2087/32 : ℝ) + Polynomial.X * (Polynomial.C (-6941/256 : ℝ) + Polynomial.X * 0)))))))))), (Polynomial.C (-175/256 : ℝ) + Polynomial.X * (Polynomial.C (311/64 : ℝ) + Polynomial.X * (Polynomial.C (-3679/256 : ℝ) + Polynomial.X * (Polynomial.C (35/2 : ℝ) + Polynomial.X * (Polynomial.C (7229/256 : ℝ) + Polynomial.X * (Polynomial.C (-5623/128 : ℝ) + Polynomial.X * (Polynomial.C (-1237/32 : ℝ) + Polynomial.X * (Polynomial.C (9201/256 : ℝ) + Polynomial.X * (Polynomial.C (2883/256 : ℝ) + Polynomial.X * 0))))))))), (Polynomial.C (-41/64 : ℝ) + Polynomial.X * (Polynomial.C (575/256 : ℝ) + Polynomial.X * (Polynomial.C (1579/256 : ℝ) + Polynomial.X * (Polynomial.C (-1635/128 : ℝ) + Polynomial.X * (Polynomial.C (-2975/256 : ℝ) + Polynomial.X * (Polynomial.C (10593/256 : ℝ) + Polynomial.X * (Polynomial.C (-1381/64 : ℝ) + Polynomial.X * (Polynomial.C (-6213/256 : ℝ) + Polynomial.X * (Polynomial.C (5607/256 : ℝ) + Polynomial.X * 0))))))))), 0],
      ![(Polynomial.C (7/64 : ℝ) + Polynomial.X * (Polynomial.C (-641/128 : ℝ) + Polynomial.X * (Polynomial.C (6819/256 : ℝ) + Polynomial.X * (Polynomial.C (-7107/128 : ℝ) + Polynomial.X * (Polynomial.C (7837/128 : ℝ) + Polynomial.X * (Polynomial.C (-7659/128 : ℝ) + Polynomial.X * (Polynomial.C (15357/256 : ℝ) + Polynomial.X * (Polynomial.C (-6451/256 : ℝ) + Polynomial.X * (Polynomial.C (-2937/256 : ℝ) + Polynomial.X * (Polynomial.C (581/64 : ℝ) + Polynomial.X * 0)))))))))), (Polynomial.C (-41/64 : ℝ) + Polynomial.X * (Polynomial.C (575/256 : ℝ) + Polynomial.X * (Polynomial.C (1579/256 : ℝ) + Polynomial.X * (Polynomial.C (-1635/128 : ℝ) + Polynomial.X * (Polynomial.C (-2975/256 : ℝ) + Polynomial.X * (Polynomial.C (10593/256 : ℝ) + Polynomial.X * (Polynomial.C (-1381/64 : ℝ) + Polynomial.X * (Polynomial.C (-6213/256 : ℝ) + Polynomial.X * (Polynomial.C (5607/256 : ℝ) + Polynomial.X * 0))))))))), (Polynomial.C (-11/256 : ℝ) + Polynomial.X * (Polynomial.C (289/256 : ℝ) + Polynomial.X * (Polynomial.C (-7/64 : ℝ) + Polynomial.X * (Polynomial.C (-471/32 : ℝ) + Polynomial.X * (Polynomial.C (1475/64 : ℝ) + Polynomial.X * (Polynomial.C (-663/64 : ℝ) + Polynomial.X * (Polynomial.C (2777/128 : ℝ) + Polynomial.X * (Polynomial.C (-11911/256 : ℝ) + Polynomial.X * (Polynomial.C (3281/128 : ℝ) + Polynomial.X * 0))))))))), 0],
      ![0, 0, 0, (Polynomial.C (259/256 : ℝ) + Polynomial.X * (Polynomial.C (-77/32 : ℝ) + Polynomial.X * (Polynomial.C (295/256 : ℝ) + Polynomial.X * (Polynomial.C (55/64 : ℝ) + Polynomial.X * (Polynomial.C (-257/256 : ℝ) + Polynomial.X * (Polynomial.C (-247/128 : ℝ) + Polynomial.X * (Polynomial.C (-11/8 : ℝ) + Polynomial.X * (Polynomial.C (109/256 : ℝ) + Polynomial.X * (Polynomial.C (773/256 : ℝ) + Polynomial.X * 0)))))))))]];
    H.transpose = H ∧
      ((Polynomial.X - 1 : Polynomial ℝ)^2 ∣ H 0 0) ∧
      (∀ i : Fin 4, i ≠ 0 →
        (Polynomial.X - 1 : Polynomial ℝ) ∣ H 0 i) ∧
      (∀ i : Fin 4, i ≠ 0 →
        (Polynomial.X - 1 : Polynomial ℝ) ∣ H i 0)  := by
  change H7.transpose = H7 ∧
    ((Polynomial.X - 1 : Polynomial Real)^2 ∣ H7 0 0) ∧
    (∀ i : Fin 4, i ≠ 0 → (Polynomial.X - 1 : Polynomial Real) ∣ H7 0 i) ∧
    (∀ i : Fin 4, i ≠ 0 → (Polynomial.X - 1 : Polynomial Real) ∣ H7 i 0)
  refine ⟨H7_symmetric, ?_, H7_row, H7_col⟩
  rw [H7_00]
  exact dvd_00
end CPhysZeroCorrectionBlock7PoleDivisibility165
