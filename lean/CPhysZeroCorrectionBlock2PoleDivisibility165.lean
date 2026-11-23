import CPhysData
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
set_option autoImplicit false
open scoped Matrix
namespace CPhysZeroCorrectionBlock2PoleDivisibility165

noncomputable def p00 : Polynomial ℝ := (Polynomial.C (59/256 : ℝ) + Polynomial.X * (Polynomial.C (481/256 : ℝ) + Polynomial.X * (Polynomial.C (-5375/128 : ℝ) + Polynomial.X * (Polynomial.C (65123/256 : ℝ) + Polynomial.X * (Polynomial.C (-148745/256 : ℝ) + Polynomial.X * (Polynomial.C (90609/256 : ℝ) + Polynomial.X * (Polynomial.C (14815/32 : ℝ) + Polynomial.X * (Polynomial.C (-118479/256 : ℝ) + Polynomial.X * (Polynomial.C (-117613/256 : ℝ) + Polynomial.X * (Polynomial.C (45307/64 : ℝ) + Polynomial.X * (Polynomial.C (-60433/256 : ℝ) + Polynomial.X * 0)))))))))))
noncomputable def p01 : Polynomial ℝ := (Polynomial.C (-5/256 : ℝ) + Polynomial.X * (Polynomial.C (245/128 : ℝ) + Polynomial.X * (Polynomial.C (-10871/256 : ℝ) + Polynomial.X * (Polynomial.C (66475/256 : ℝ) + Polynomial.X * (Polynomial.C (-146407/256 : ℝ) + Polynomial.X * (Polynomial.C (24387/64 : ℝ) + Polynomial.X * (Polynomial.C (65733/256 : ℝ) + Polynomial.X * (Polynomial.C (-92271/256 : ℝ) + Polynomial.X * (Polynomial.C (2485/256 : ℝ) + Polynomial.X * (Polynomial.C (16823/256 : ℝ) + Polynomial.X * 0))))))))))
noncomputable def p11 : Polynomial ℝ := (Polynomial.C (49/128 : ℝ) + Polynomial.X * (Polynomial.C (479/256 : ℝ) + Polynomial.X * (Polynomial.C (-4005/128 : ℝ) + Polynomial.X * (Polynomial.C (41719/256 : ℝ) + Polynomial.X * (Polynomial.C (-9433/32 : ℝ) + Polynomial.X * (Polynomial.C (9253/128 : ℝ) + Polynomial.X * (Polynomial.C (65099/256 : ℝ) + Polynomial.X * (Polynomial.C (-2757/16 : ℝ) + Polynomial.X * (Polynomial.C (1551/256 : ℝ) + Polynomial.X * 0)))))))))
noncomputable def fixedH : Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
  ![![p00, p01, 0, 0], ![p01, p11, 0, 0], ![0,0,0,0], ![0,0,0,0]]

theorem p00_eval_one : p00.eval 1 = 0 := by
  norm_num [p00, Polynomial.eval_add, Polynomial.eval_mul]

theorem p00_derivative_eval_one : p00.derivative.eval 1 = 0 := by
  simp only [p00, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_zero,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_zero, Polynomial.eval_one]
  norm_num

theorem p01_eval_one : p01.eval 1 = 0 := by
  norm_num [p01, Polynomial.eval_add, Polynomial.eval_mul]

theorem square_dvd_of_value_derivative_zero (p : Polynomial ℝ)
    (h0 : p.eval 1 = 0) (h1 : p.derivative.eval 1 = 0) :
    (Polynomial.X - 1 : Polynomial ℝ)^2 ∣ p := by
  have hd : (Polynomial.X - 1 : Polynomial ℝ) ∣ p := by
    simpa only [Polynomial.C_1] using
      (Polynomial.dvd_iff_isRoot.mpr h0)
  obtain ⟨q, hq⟩ := hd
  have hq0 : q.eval 1 = 0 := by
    have h := congrArg (fun a : Polynomial ℝ => a.derivative.eval 1) hq
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_zero, sub_zero, sub_self,
      one_mul, zero_mul, add_zero] at h
    rw [h1] at h
    exact h.symm
  have hqd : (Polynomial.X - 1 : Polynomial ℝ) ∣ q := by
    simpa only [Polynomial.C_1] using (Polynomial.dvd_iff_isRoot.mpr hq0)
  obtain ⟨r, hr⟩ := hqd
  exact ⟨r, by rw [hq, hr, pow_two, mul_assoc]⟩

theorem p00_double_dvd : (Polynomial.X - 1 : Polynomial ℝ)^2 ∣ p00 :=
  square_dvd_of_value_derivative_zero p00 p00_eval_one p00_derivative_eval_one

theorem p01_single_dvd : (Polynomial.X - 1 : Polynomial ℝ) ∣ p01 := by
  simpa only [Polynomial.C_1] using (Polynomial.dvd_iff_isRoot.mpr p01_eval_one)

theorem fixedH_symmetric : fixedH.transpose = fixedH := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem fixedH_00 : fixedH 0 0 = p00 := rfl
theorem fixedH_01 : fixedH 0 1 = p01 := rfl
theorem fixedH_10 : fixedH 1 0 = p01 := rfl
theorem fixedH_11 : fixedH 1 1 = p11 := rfl

theorem fixedH_kernel_row : ∀ i : Fin 4, i ≠ 0 →
    (Polynomial.X - 1 : Polynomial ℝ) ∣ fixedH 0 i := by
  intro i hi
  fin_cases i
  · exact False.elim (hi rfl)
  · exact p01_single_dvd
  · exact dvd_zero _
  · exact dvd_zero _

theorem fixedH_kernel_column : ∀ i : Fin 4, i ≠ 0 →
    (Polynomial.X - 1 : Polynomial ℝ) ∣ fixedH i 0 := by
  intro i hi
  fin_cases i
  · exact False.elim (hi rfl)
  · exact p01_single_dvd
  · exact dvd_zero _
  · exact dvd_zero _

theorem literal_H2_pole_divisibility :
    let H : Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
      ![![(Polynomial.C (59/256 : ℝ) + Polynomial.X * (Polynomial.C (481/256 : ℝ) + Polynomial.X * (Polynomial.C (-5375/128 : ℝ) + Polynomial.X * (Polynomial.C (65123/256 : ℝ) + Polynomial.X * (Polynomial.C (-148745/256 : ℝ) + Polynomial.X * (Polynomial.C (90609/256 : ℝ) + Polynomial.X * (Polynomial.C (14815/32 : ℝ) + Polynomial.X * (Polynomial.C (-118479/256 : ℝ) + Polynomial.X * (Polynomial.C (-117613/256 : ℝ) + Polynomial.X * (Polynomial.C (45307/64 : ℝ) + Polynomial.X * (Polynomial.C (-60433/256 : ℝ) + Polynomial.X * 0))))))))))), (Polynomial.C (-5/256 : ℝ) + Polynomial.X * (Polynomial.C (245/128 : ℝ) + Polynomial.X * (Polynomial.C (-10871/256 : ℝ) + Polynomial.X * (Polynomial.C (66475/256 : ℝ) + Polynomial.X * (Polynomial.C (-146407/256 : ℝ) + Polynomial.X * (Polynomial.C (24387/64 : ℝ) + Polynomial.X * (Polynomial.C (65733/256 : ℝ) + Polynomial.X * (Polynomial.C (-92271/256 : ℝ) + Polynomial.X * (Polynomial.C (2485/256 : ℝ) + Polynomial.X * (Polynomial.C (16823/256 : ℝ) + Polynomial.X * 0)))))))))), 0, 0],
      ![(Polynomial.C (-5/256 : ℝ) + Polynomial.X * (Polynomial.C (245/128 : ℝ) + Polynomial.X * (Polynomial.C (-10871/256 : ℝ) + Polynomial.X * (Polynomial.C (66475/256 : ℝ) + Polynomial.X * (Polynomial.C (-146407/256 : ℝ) + Polynomial.X * (Polynomial.C (24387/64 : ℝ) + Polynomial.X * (Polynomial.C (65733/256 : ℝ) + Polynomial.X * (Polynomial.C (-92271/256 : ℝ) + Polynomial.X * (Polynomial.C (2485/256 : ℝ) + Polynomial.X * (Polynomial.C (16823/256 : ℝ) + Polynomial.X * 0)))))))))), (Polynomial.C (49/128 : ℝ) + Polynomial.X * (Polynomial.C (479/256 : ℝ) + Polynomial.X * (Polynomial.C (-4005/128 : ℝ) + Polynomial.X * (Polynomial.C (41719/256 : ℝ) + Polynomial.X * (Polynomial.C (-9433/32 : ℝ) + Polynomial.X * (Polynomial.C (9253/128 : ℝ) + Polynomial.X * (Polynomial.C (65099/256 : ℝ) + Polynomial.X * (Polynomial.C (-2757/16 : ℝ) + Polynomial.X * (Polynomial.C (1551/256 : ℝ) + Polynomial.X * 0))))))))), 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]];
    H.transpose = H ∧
      ((Polynomial.X - 1 : Polynomial ℝ)^2 ∣ H 0 0) ∧
      (∀ i : Fin 4, i ≠ 0 →
        (Polynomial.X - 1 : Polynomial ℝ) ∣ H 0 i) ∧
      (∀ i : Fin 4, i ≠ 0 →
        (Polynomial.X - 1 : Polynomial ℝ) ∣ H i 0) := by
  change fixedH.transpose = fixedH ∧
    ((Polynomial.X - 1 : Polynomial ℝ)^2 ∣ fixedH 0 0) ∧
    (∀ i : Fin 4, i ≠ 0 → (Polynomial.X - 1 : Polynomial ℝ) ∣ fixedH 0 i) ∧
    (∀ i : Fin 4, i ≠ 0 → (Polynomial.X - 1 : Polynomial ℝ) ∣ fixedH i 0)
  exact ⟨fixedH_symmetric, p00_double_dvd, fixedH_kernel_row, fixedH_kernel_column⟩

end CPhysZeroCorrectionBlock2PoleDivisibility165
