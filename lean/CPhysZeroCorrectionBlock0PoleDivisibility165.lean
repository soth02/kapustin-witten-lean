import CPhysData
import Mathlib.Algebra.Polynomial.Roots
set_option autoImplicit false
open scoped Matrix
namespace CPhysZeroCorrectionBlock0PoleDivisibility165
noncomputable def H0 : Matrix (Fin 4) (Fin 4) (Polynomial Real) :=
      ![![(Polynomial.C (173/256 : Real) + Polynomial.X * (Polynomial.C (211/256 : Real) + Polynomial.X * (Polynomial.C (-5035/256 : Real) + Polynomial.X * (Polynomial.C (4291/64 : Real) + Polynomial.X * (Polynomial.C (-22799/256 : Real) + Polynomial.X * (Polynomial.C (7991/256 : Real) + Polynomial.X * (Polynomial.C (5543/256 : Real) + Polynomial.X * (Polynomial.C (-65/8 : Real) + Polynomial.X * (Polynomial.C (523/256 : Real) + Polynomial.X * (Polynomial.C (-909/64 : Real) + Polynomial.X * (Polynomial.C (1945/256 : Real) + Polynomial.X * 0))))))))))), (Polynomial.C (-1/16 : Real) + Polynomial.X * (Polynomial.C (1061/256 : Real) + Polynomial.X * (Polynomial.C (-2959/128 : Real) + Polynomial.X * (Polynomial.C (12649/256 : Real) + Polynomial.X * (Polynomial.C (-14241/256 : Real) + Polynomial.X * (Polynomial.C (1741/32 : Real) + Polynomial.X * (Polynomial.C (-13091/256 : Real) + Polynomial.X * (Polynomial.C (265/16 : Real) + Polynomial.X * (Polynomial.C (1761/128 : Real) + Polynomial.X * (Polynomial.C (-1067/128 : Real) + Polynomial.X * 0)))))))))), (Polynomial.C (15/128 : Real) + Polynomial.X * (Polynomial.C (-971/128 : Real) + Polynomial.X * (Polynomial.C (8711/256 : Real) + Polynomial.X * (Polynomial.C (-5599/128 : Real) + Polynomial.X * (Polynomial.C (-2211/256 : Real) + Polynomial.X * (Polynomial.C (17239/256 : Real) + Polynomial.X * (Polynomial.C (-12681/256 : Real) + Polynomial.X * (Polynomial.C (-1623/64 : Real) + Polynomial.X * (Polynomial.C (1851/32 : Real) + Polynomial.X * (Polynomial.C (-783/32 : Real) + Polynomial.X * 0)))))))))), 0],
      ![(Polynomial.C (-1/16 : Real) + Polynomial.X * (Polynomial.C (1061/256 : Real) + Polynomial.X * (Polynomial.C (-2959/128 : Real) + Polynomial.X * (Polynomial.C (12649/256 : Real) + Polynomial.X * (Polynomial.C (-14241/256 : Real) + Polynomial.X * (Polynomial.C (1741/32 : Real) + Polynomial.X * (Polynomial.C (-13091/256 : Real) + Polynomial.X * (Polynomial.C (265/16 : Real) + Polynomial.X * (Polynomial.C (1761/128 : Real) + Polynomial.X * (Polynomial.C (-1067/128 : Real) + Polynomial.X * 0)))))))))), (Polynomial.C (-7/256 : Real) + Polynomial.X * (Polynomial.C (347/256 : Real) + Polynomial.X * (Polynomial.C (-339/256 : Real) + Polynomial.X * (Polynomial.C (-3271/256 : Real) + Polynomial.X * (Polynomial.C (5817/256 : Real) + Polynomial.X * (Polynomial.C (-2683/256 : Real) + Polynomial.X * (Polynomial.C (255/16 : Real) + Polynomial.X * (Polynomial.C (-4615/128 : Real) + Polynomial.X * (Polynomial.C (5105/256 : Real) + Polynomial.X * 0))))))))), (Polynomial.C (39/64 : Real) + Polynomial.X * (Polynomial.C (-337/128 : Real) + Polynomial.X * (Polynomial.C (-1209/256 : Real) + Polynomial.X * (Polynomial.C (2863/256 : Real) + Polynomial.X * (Polynomial.C (2829/256 : Real) + Polynomial.X * (Polynomial.C (-9609/256 : Real) + Polynomial.X * (Polynomial.C (2171/128 : Real) + Polynomial.X * (Polynomial.C (1583/64 : Real) + Polynomial.X * (Polynomial.C (-641/32 : Real) + Polynomial.X * 0))))))))), 0],
      ![(Polynomial.C (15/128 : Real) + Polynomial.X * (Polynomial.C (-971/128 : Real) + Polynomial.X * (Polynomial.C (8711/256 : Real) + Polynomial.X * (Polynomial.C (-5599/128 : Real) + Polynomial.X * (Polynomial.C (-2211/256 : Real) + Polynomial.X * (Polynomial.C (17239/256 : Real) + Polynomial.X * (Polynomial.C (-12681/256 : Real) + Polynomial.X * (Polynomial.C (-1623/64 : Real) + Polynomial.X * (Polynomial.C (1851/32 : Real) + Polynomial.X * (Polynomial.C (-783/32 : Real) + Polynomial.X * 0)))))))))), (Polynomial.C (39/64 : Real) + Polynomial.X * (Polynomial.C (-337/128 : Real) + Polynomial.X * (Polynomial.C (-1209/256 : Real) + Polynomial.X * (Polynomial.C (2863/256 : Real) + Polynomial.X * (Polynomial.C (2829/256 : Real) + Polynomial.X * (Polynomial.C (-9609/256 : Real) + Polynomial.X * (Polynomial.C (2171/128 : Real) + Polynomial.X * (Polynomial.C (1583/64 : Real) + Polynomial.X * (Polynomial.C (-641/32 : Real) + Polynomial.X * 0))))))))), (Polynomial.C (-159/256 : Real) + Polynomial.X * (Polynomial.C (1411/256 : Real) + Polynomial.X * (Polynomial.C (-3949/256 : Real) + Polynomial.X * (Polynomial.C (2229/128 : Real) + Polynomial.X * (Polynomial.C (3213/128 : Real) + Polynomial.X * (Polynomial.C (-10071/256 : Real) + Polynomial.X * (Polynomial.C (-2179/64 : Real) + Polynomial.X * (Polynomial.C (8127/256 : Real) + Polynomial.X * (Polynomial.C (2439/256 : Real) + Polynomial.X * 0))))))))), 0],
      ![0, 0, 0, (Polynomial.C (249/256 : Real) + Polynomial.X * (Polynomial.C (-281/128 : Real) + Polynomial.X * (Polynomial.C (241/256 : Real) + Polynomial.X * (Polynomial.C (183/256 : Real) + Polynomial.X * (Polynomial.C (-57/64 : Real) + Polynomial.X * (Polynomial.C (-431/256 : Real) + Polynomial.X * (Polynomial.C (-305/256 : Real) + Polynomial.X * (Polynomial.C (49/128 : Real) + Polynomial.X * (Polynomial.C (677/256 : Real) + Polynomial.X * 0)))))))))]]

theorem entry00 : H0 0 0 = (Polynomial.C (173/256 : Real) + Polynomial.X * (Polynomial.C (211/256 : Real) + Polynomial.X * (Polynomial.C (-5035/256 : Real) + Polynomial.X * (Polynomial.C (4291/64 : Real) + Polynomial.X * (Polynomial.C (-22799/256 : Real) + Polynomial.X * (Polynomial.C (7991/256 : Real) + Polynomial.X * (Polynomial.C (5543/256 : Real) + Polynomial.X * (Polynomial.C (-65/8 : Real) + Polynomial.X * (Polynomial.C (523/256 : Real) + Polynomial.X * (Polynomial.C (-909/64 : Real) + Polynomial.X * (Polynomial.C (1945/256 : Real) + Polynomial.X * 0))))))))))) := rfl

theorem entry01 : H0 0 1 = (Polynomial.C (-1/16 : Real) + Polynomial.X * (Polynomial.C (1061/256 : Real) + Polynomial.X * (Polynomial.C (-2959/128 : Real) + Polynomial.X * (Polynomial.C (12649/256 : Real) + Polynomial.X * (Polynomial.C (-14241/256 : Real) + Polynomial.X * (Polynomial.C (1741/32 : Real) + Polynomial.X * (Polynomial.C (-13091/256 : Real) + Polynomial.X * (Polynomial.C (265/16 : Real) + Polynomial.X * (Polynomial.C (1761/128 : Real) + Polynomial.X * (Polynomial.C (-1067/128 : Real) + Polynomial.X * 0)))))))))) := rfl

theorem entry02 : H0 0 2 = (Polynomial.C (15/128 : Real) + Polynomial.X * (Polynomial.C (-971/128 : Real) + Polynomial.X * (Polynomial.C (8711/256 : Real) + Polynomial.X * (Polynomial.C (-5599/128 : Real) + Polynomial.X * (Polynomial.C (-2211/256 : Real) + Polynomial.X * (Polynomial.C (17239/256 : Real) + Polynomial.X * (Polynomial.C (-12681/256 : Real) + Polynomial.X * (Polynomial.C (-1623/64 : Real) + Polynomial.X * (Polynomial.C (1851/32 : Real) + Polynomial.X * (Polynomial.C (-783/32 : Real) + Polynomial.X * 0)))))))))) := rfl

theorem entry11 : H0 1 1 = (Polynomial.C (-7/256 : Real) + Polynomial.X * (Polynomial.C (347/256 : Real) + Polynomial.X * (Polynomial.C (-339/256 : Real) + Polynomial.X * (Polynomial.C (-3271/256 : Real) + Polynomial.X * (Polynomial.C (5817/256 : Real) + Polynomial.X * (Polynomial.C (-2683/256 : Real) + Polynomial.X * (Polynomial.C (255/16 : Real) + Polynomial.X * (Polynomial.C (-4615/128 : Real) + Polynomial.X * (Polynomial.C (5105/256 : Real) + Polynomial.X * 0))))))))) := rfl

theorem entry12 : H0 1 2 = (Polynomial.C (39/64 : Real) + Polynomial.X * (Polynomial.C (-337/128 : Real) + Polynomial.X * (Polynomial.C (-1209/256 : Real) + Polynomial.X * (Polynomial.C (2863/256 : Real) + Polynomial.X * (Polynomial.C (2829/256 : Real) + Polynomial.X * (Polynomial.C (-9609/256 : Real) + Polynomial.X * (Polynomial.C (2171/128 : Real) + Polynomial.X * (Polynomial.C (1583/64 : Real) + Polynomial.X * (Polynomial.C (-641/32 : Real) + Polynomial.X * 0))))))))) := rfl

theorem entry22 : H0 2 2 = (Polynomial.C (-159/256 : Real) + Polynomial.X * (Polynomial.C (1411/256 : Real) + Polynomial.X * (Polynomial.C (-3949/256 : Real) + Polynomial.X * (Polynomial.C (2229/128 : Real) + Polynomial.X * (Polynomial.C (3213/128 : Real) + Polynomial.X * (Polynomial.C (-10071/256 : Real) + Polynomial.X * (Polynomial.C (-2179/64 : Real) + Polynomial.X * (Polynomial.C (8127/256 : Real) + Polynomial.X * (Polynomial.C (2439/256 : Real) + Polynomial.X * 0))))))))) := rfl

theorem entry33 : H0 3 3 = (Polynomial.C (249/256 : Real) + Polynomial.X * (Polynomial.C (-281/128 : Real) + Polynomial.X * (Polynomial.C (241/256 : Real) + Polynomial.X * (Polynomial.C (183/256 : Real) + Polynomial.X * (Polynomial.C (-57/64 : Real) + Polynomial.X * (Polynomial.C (-431/256 : Real) + Polynomial.X * (Polynomial.C (-305/256 : Real) + Polynomial.X * (Polynomial.C (49/128 : Real) + Polynomial.X * (Polynomial.C (677/256 : Real) + Polynomial.X * 0))))))))) := rfl

noncomputable def quotient00 : Polynomial Real := (Polynomial.C (173/256 : Real) + Polynomial.X * (Polynomial.C (557/256 : Real) + Polynomial.X * (Polynomial.C (-2047/128 : Real) + Polynomial.X * (Polynomial.C (8419/256 : Real) + Polynomial.X * (Polynomial.C (-1867/256 : Real) + Polynomial.X * (Polynomial.C (-2081/128 : Real) + Polynomial.X * (Polynomial.C (-457/128 : Real) + Polynomial.X * (Polynomial.C (127/128 : Real) + Polynomial.X * (Polynomial.C (1945/256 : Real) + Polynomial.X * 0)))))))))

theorem factor00 : H0 0 0 = (Polynomial.X - 1 : Polynomial Real)^2 * quotient00 := by
  rw [entry00]
  apply Polynomial.funext
  intro x
  simp only [quotient00, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_zero]
  ring

noncomputable def quotient01 : Polynomial Real := (Polynomial.C (1/16 : Real) + Polynomial.X * (Polynomial.C (-1045/256 : Real) + Polynomial.X * (Polynomial.C (4873/256 : Real) + Polynomial.X * (Polynomial.C (-243/8 : Real) + Polynomial.X * (Polynomial.C (6465/256 : Real) + Polynomial.X * (Polynomial.C (-7463/256 : Real) + Polynomial.X * (Polynomial.C (1407/64 : Real) + Polynomial.X * (Polynomial.C (347/64 : Real) + Polynomial.X * (Polynomial.C (-1067/128 : Real) + Polynomial.X * 0)))))))))

theorem factor01 : H0 0 1 = (Polynomial.X - 1 : Polynomial Real) * quotient01 := by
  rw [entry01]
  apply Polynomial.funext
  intro x
  simp only [quotient01, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_zero]
  ring

noncomputable def quotient02 : Polynomial Real := (Polynomial.C (-15/128 : Real) + Polynomial.X * (Polynomial.C (239/32 : Real) + Polynomial.X * (Polynomial.C (-6799/256 : Real) + Polynomial.X * (Polynomial.C (4399/256 : Real) + Polynomial.X * (Polynomial.C (3305/128 : Real) + Polynomial.X * (Polynomial.C (-10629/256 : Real) + Polynomial.X * (Polynomial.C (513/64 : Real) + Polynomial.X * (Polynomial.C (267/8 : Real) + Polynomial.X * (Polynomial.C (-783/32 : Real) + Polynomial.X * 0)))))))))

theorem factor02 : H0 0 2 = (Polynomial.X - 1 : Polynomial Real) * quotient02 := by
  rw [entry02]
  apply Polynomial.funext
  intro x
  simp only [quotient02, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_zero]
  ring

theorem H0_symmetric : H0.transpose = H0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem H0_kernel_double : (Polynomial.X - 1 : Polynomial Real)^2 ∣ H0 0 0 := ⟨quotient00, factor00⟩

theorem H0_kernel_row (i : Fin 4) (hi : i ≠ 0) : (Polynomial.X - 1 : Polynomial Real) ∣ H0 0 i := by
  fin_cases i
  · exact False.elim (hi rfl)
  · exact ⟨quotient01, factor01⟩
  · exact ⟨quotient02, factor02⟩
  · change (Polynomial.X - 1 : Polynomial Real) ∣ 0
    exact dvd_zero _

theorem H0_kernel_col (i : Fin 4) (hi : i ≠ 0) : (Polynomial.X - 1 : Polynomial Real) ∣ H0 i 0 := by
  have h : H0 i 0 = H0 0 i := congrFun (congrFun H0_symmetric 0) i
  rw [h]
  exact H0_kernel_row i hi

theorem literal_H0_pole_divisibility :
    let H : Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
      ![![(Polynomial.C (173/256 : ℝ) + Polynomial.X * (Polynomial.C (211/256 : ℝ) + Polynomial.X * (Polynomial.C (-5035/256 : ℝ) + Polynomial.X * (Polynomial.C (4291/64 : ℝ) + Polynomial.X * (Polynomial.C (-22799/256 : ℝ) + Polynomial.X * (Polynomial.C (7991/256 : ℝ) + Polynomial.X * (Polynomial.C (5543/256 : ℝ) + Polynomial.X * (Polynomial.C (-65/8 : ℝ) + Polynomial.X * (Polynomial.C (523/256 : ℝ) + Polynomial.X * (Polynomial.C (-909/64 : ℝ) + Polynomial.X * (Polynomial.C (1945/256 : ℝ) + Polynomial.X * 0))))))))))), (Polynomial.C (-1/16 : ℝ) + Polynomial.X * (Polynomial.C (1061/256 : ℝ) + Polynomial.X * (Polynomial.C (-2959/128 : ℝ) + Polynomial.X * (Polynomial.C (12649/256 : ℝ) + Polynomial.X * (Polynomial.C (-14241/256 : ℝ) + Polynomial.X * (Polynomial.C (1741/32 : ℝ) + Polynomial.X * (Polynomial.C (-13091/256 : ℝ) + Polynomial.X * (Polynomial.C (265/16 : ℝ) + Polynomial.X * (Polynomial.C (1761/128 : ℝ) + Polynomial.X * (Polynomial.C (-1067/128 : ℝ) + Polynomial.X * 0)))))))))), (Polynomial.C (15/128 : ℝ) + Polynomial.X * (Polynomial.C (-971/128 : ℝ) + Polynomial.X * (Polynomial.C (8711/256 : ℝ) + Polynomial.X * (Polynomial.C (-5599/128 : ℝ) + Polynomial.X * (Polynomial.C (-2211/256 : ℝ) + Polynomial.X * (Polynomial.C (17239/256 : ℝ) + Polynomial.X * (Polynomial.C (-12681/256 : ℝ) + Polynomial.X * (Polynomial.C (-1623/64 : ℝ) + Polynomial.X * (Polynomial.C (1851/32 : ℝ) + Polynomial.X * (Polynomial.C (-783/32 : ℝ) + Polynomial.X * 0)))))))))), 0],
      ![(Polynomial.C (-1/16 : ℝ) + Polynomial.X * (Polynomial.C (1061/256 : ℝ) + Polynomial.X * (Polynomial.C (-2959/128 : ℝ) + Polynomial.X * (Polynomial.C (12649/256 : ℝ) + Polynomial.X * (Polynomial.C (-14241/256 : ℝ) + Polynomial.X * (Polynomial.C (1741/32 : ℝ) + Polynomial.X * (Polynomial.C (-13091/256 : ℝ) + Polynomial.X * (Polynomial.C (265/16 : ℝ) + Polynomial.X * (Polynomial.C (1761/128 : ℝ) + Polynomial.X * (Polynomial.C (-1067/128 : ℝ) + Polynomial.X * 0)))))))))), (Polynomial.C (-7/256 : ℝ) + Polynomial.X * (Polynomial.C (347/256 : ℝ) + Polynomial.X * (Polynomial.C (-339/256 : ℝ) + Polynomial.X * (Polynomial.C (-3271/256 : ℝ) + Polynomial.X * (Polynomial.C (5817/256 : ℝ) + Polynomial.X * (Polynomial.C (-2683/256 : ℝ) + Polynomial.X * (Polynomial.C (255/16 : ℝ) + Polynomial.X * (Polynomial.C (-4615/128 : ℝ) + Polynomial.X * (Polynomial.C (5105/256 : ℝ) + Polynomial.X * 0))))))))), (Polynomial.C (39/64 : ℝ) + Polynomial.X * (Polynomial.C (-337/128 : ℝ) + Polynomial.X * (Polynomial.C (-1209/256 : ℝ) + Polynomial.X * (Polynomial.C (2863/256 : ℝ) + Polynomial.X * (Polynomial.C (2829/256 : ℝ) + Polynomial.X * (Polynomial.C (-9609/256 : ℝ) + Polynomial.X * (Polynomial.C (2171/128 : ℝ) + Polynomial.X * (Polynomial.C (1583/64 : ℝ) + Polynomial.X * (Polynomial.C (-641/32 : ℝ) + Polynomial.X * 0))))))))), 0],
      ![(Polynomial.C (15/128 : ℝ) + Polynomial.X * (Polynomial.C (-971/128 : ℝ) + Polynomial.X * (Polynomial.C (8711/256 : ℝ) + Polynomial.X * (Polynomial.C (-5599/128 : ℝ) + Polynomial.X * (Polynomial.C (-2211/256 : ℝ) + Polynomial.X * (Polynomial.C (17239/256 : ℝ) + Polynomial.X * (Polynomial.C (-12681/256 : ℝ) + Polynomial.X * (Polynomial.C (-1623/64 : ℝ) + Polynomial.X * (Polynomial.C (1851/32 : ℝ) + Polynomial.X * (Polynomial.C (-783/32 : ℝ) + Polynomial.X * 0)))))))))), (Polynomial.C (39/64 : ℝ) + Polynomial.X * (Polynomial.C (-337/128 : ℝ) + Polynomial.X * (Polynomial.C (-1209/256 : ℝ) + Polynomial.X * (Polynomial.C (2863/256 : ℝ) + Polynomial.X * (Polynomial.C (2829/256 : ℝ) + Polynomial.X * (Polynomial.C (-9609/256 : ℝ) + Polynomial.X * (Polynomial.C (2171/128 : ℝ) + Polynomial.X * (Polynomial.C (1583/64 : ℝ) + Polynomial.X * (Polynomial.C (-641/32 : ℝ) + Polynomial.X * 0))))))))), (Polynomial.C (-159/256 : ℝ) + Polynomial.X * (Polynomial.C (1411/256 : ℝ) + Polynomial.X * (Polynomial.C (-3949/256 : ℝ) + Polynomial.X * (Polynomial.C (2229/128 : ℝ) + Polynomial.X * (Polynomial.C (3213/128 : ℝ) + Polynomial.X * (Polynomial.C (-10071/256 : ℝ) + Polynomial.X * (Polynomial.C (-2179/64 : ℝ) + Polynomial.X * (Polynomial.C (8127/256 : ℝ) + Polynomial.X * (Polynomial.C (2439/256 : ℝ) + Polynomial.X * 0))))))))), 0],
      ![0, 0, 0, (Polynomial.C (249/256 : ℝ) + Polynomial.X * (Polynomial.C (-281/128 : ℝ) + Polynomial.X * (Polynomial.C (241/256 : ℝ) + Polynomial.X * (Polynomial.C (183/256 : ℝ) + Polynomial.X * (Polynomial.C (-57/64 : ℝ) + Polynomial.X * (Polynomial.C (-431/256 : ℝ) + Polynomial.X * (Polynomial.C (-305/256 : ℝ) + Polynomial.X * (Polynomial.C (49/128 : ℝ) + Polynomial.X * (Polynomial.C (677/256 : ℝ) + Polynomial.X * 0)))))))))]];
    H.transpose = H ∧
      ((Polynomial.X - 1 : Polynomial ℝ)^2 ∣ H 0 0) ∧
      (∀ i : Fin 4, i ≠ 0 →
        (Polynomial.X - 1 : Polynomial ℝ) ∣ H 0 i) ∧
      (∀ i : Fin 4, i ≠ 0 →
        (Polynomial.X - 1 : Polynomial ℝ) ∣ H i 0) := by
  change H0.transpose = H0 ∧ _
  exact ⟨H0_symmetric, H0_kernel_double, H0_kernel_row, H0_kernel_col⟩
end CPhysZeroCorrectionBlock0PoleDivisibility165
