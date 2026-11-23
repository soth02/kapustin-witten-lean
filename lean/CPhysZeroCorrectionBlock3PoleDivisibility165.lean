import CPhysData
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
set_option autoImplicit false
open scoped Matrix

namespace CPhysZeroCorrectionBlock3PoleDivisibility165


theorem single_factor {p : Polynomial ℝ} (hp : p.eval 1 = 0) :
    (Polynomial.X - 1 : Polynomial ℝ) ∣ p := by
  simpa only [Polynomial.C_1] using
    (Polynomial.dvd_iff_isRoot.mpr hp : Polynomial.X - Polynomial.C (1 : ℝ) ∣ p)

theorem double_factor {p : Polynomial ℝ}
    (hp : p.eval 1 = 0) (hd : p.derivative.eval 1 = 0) :
    (Polynomial.X - 1 : Polynomial ℝ)^2 ∣ p := by
  obtain ⟨q, hq⟩ := single_factor hp
  have he : q.eval 1 = 0 := by
    simpa [hq, Polynomial.derivative_mul] using hd
  obtain ⟨r, hr⟩ := single_factor he
  refine ⟨r, ?_⟩
  rw [hq, hr, pow_two, mul_assoc]

noncomputable def p00 : Polynomial ℝ := (Polynomial.C (1/128 : ℝ) + Polynomial.X * (Polynomial.C (95/64 : ℝ) + Polynomial.X * (Polynomial.C (-369/128 : ℝ) + Polynomial.X * (Polynomial.C (-237/128 : ℝ) + Polynomial.X * (Polynomial.C (1563/256 : ℝ) + Polynomial.X * (Polynomial.C (25/4 : ℝ) + Polynomial.X * (Polynomial.C (-3491/128 : ℝ) + Polynomial.X * (Polynomial.C (5915/256 : ℝ) + Polynomial.X * (Polynomial.C (855/128 : ℝ) + Polynomial.X * (Polynomial.C (-4833/256 : ℝ) + Polynomial.X * (Polynomial.C (1857/256 : ℝ) + Polynomial.X * 0)))))))))))

noncomputable def p01 : Polynomial ℝ := (Polynomial.C (-13/256 : ℝ) + Polynomial.X * (Polynomial.C (-99/128 : ℝ) + Polynomial.X * (Polynomial.C (711/64 : ℝ) + Polynomial.X * (Polynomial.C (-5959/128 : ℝ) + Polynomial.X * (Polynomial.C (18833/256 : ℝ) + Polynomial.X * (Polynomial.C (-6041/128 : ℝ) + Polynomial.X * (Polynomial.C (1047/128 : ℝ) + Polynomial.X * (Polynomial.C (3569/256 : ℝ) + Polynomial.X * (Polynomial.C (-1581/64 : ℝ) + Polynomial.X * (Polynomial.C (3195/256 : ℝ) + Polynomial.X * 0))))))))))

noncomputable def p03 : Polynomial ℝ := (Polynomial.C (235/256 : ℝ) + Polynomial.X * (Polynomial.C (-707/256 : ℝ) + Polynomial.X * (Polynomial.C (-39/256 : ℝ) + Polynomial.X * (Polynomial.C (-2069/256 : ℝ) + Polynomial.X * (Polynomial.C (8587/256 : ℝ) + Polynomial.X * (Polynomial.C (-1023/128 : ℝ) + Polynomial.X * (Polynomial.C (-6487/128 : ℝ) + Polynomial.X * (Polynomial.C (3287/128 : ℝ) + Polynomial.X * (Polynomial.C (7335/256 : ℝ) + Polynomial.X * (Polynomial.C (-153/8 : ℝ) + Polynomial.X * 0))))))))))

noncomputable def p11 : Polynomial ℝ := (Polynomial.C (477/256 : ℝ) + Polynomial.X * (Polynomial.C (-37/16 : ℝ) + Polynomial.X * (Polynomial.C (-1003/128 : ℝ) + Polynomial.X * (Polynomial.C (7617/256 : ℝ) + Polynomial.X * (Polynomial.C (-53/2 : ℝ) + Polynomial.X * (Polynomial.C (-321/256 : ℝ) + Polynomial.X * (Polynomial.C (21/64 : ℝ) + Polynomial.X * (Polynomial.C (-2603/256 : ℝ) + Polynomial.X * (Polynomial.C (271/16 : ℝ) + Polynomial.X * 0)))))))))

noncomputable def p13 : Polynomial ℝ := (Polynomial.C (7/64 : ℝ) + Polynomial.X * (Polynomial.C (17/16 : ℝ) + Polynomial.X * (Polynomial.C (-927/128 : ℝ) + Polynomial.X * (Polynomial.C (879/64 : ℝ) + Polynomial.X * (Polynomial.C (-1733/128 : ℝ) + Polynomial.X * (Polynomial.C (-559/32 : ℝ) + Polynomial.X * (Polynomial.C (9561/256 : ℝ) + Polynomial.X * (Polynomial.C (1271/128 : ℝ) + Polynomial.X * (Polynomial.C (-6287/256 : ℝ) + Polynomial.X * 0)))))))))

noncomputable def p22 : Polynomial ℝ := (Polynomial.C (147/256 : ℝ) + Polynomial.X * (Polynomial.C (103/256 : ℝ) + Polynomial.X * (Polynomial.C (-121/32 : ℝ) + Polynomial.X * (Polynomial.C (481/256 : ℝ) + Polynomial.X * (Polynomial.C (127/64 : ℝ) + Polynomial.X * (Polynomial.C (-11/128 : ℝ) + Polynomial.X * (Polynomial.C (-183/128 : ℝ) + Polynomial.X * (Polynomial.C (-69/64 : ℝ) + Polynomial.X * (Polynomial.C (241/256 : ℝ) + Polynomial.X * 0)))))))))

noncomputable def p33 : Polynomial ℝ := (Polynomial.C (-229/256 : ℝ) + Polynomial.X * (Polynomial.C (1361/256 : ℝ) + Polynomial.X * (Polynomial.C (-5979/256 : ℝ) + Polynomial.X * (Polynomial.C (9055/256 : ℝ) + Polynomial.X * (Polynomial.C (2533/256 : ℝ) + Polynomial.X * (Polynomial.C (-8533/256 : ℝ) + Polynomial.X * (Polynomial.C (-759/64 : ℝ) + Polynomial.X * (Polynomial.C (685/32 : ℝ) + Polynomial.X * (Polynomial.C (-551/128 : ℝ) + Polynomial.X * 0)))))))))

noncomputable def H : Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
    ![![p00, p01, 0, p03],
    ![p01, p11, 0, p13],
    ![0, 0, p22, 0],
    ![p03, p13, 0, p33]]

theorem p00_eval_one : p00.eval 1 = 0 := by
  norm_num [p00]

theorem p01_eval_one : p01.eval 1 = 0 := by
  norm_num [p01]

theorem p03_eval_one : p03.eval 1 = 0 := by
  norm_num [p03]

theorem p00_derivative_eval_one : p00.derivative.eval 1 = 0 := by
  norm_num [p00, Polynomial.derivative_mul]

theorem H_symmetric : H.transpose = H := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem H00_double : (Polynomial.X - 1 : Polynomial ℝ)^2 ∣ H 0 0 :=
  double_factor p00_eval_one p00_derivative_eval_one

theorem H0i_single (i : Fin 4) (hi : i ≠ 0) :
    (Polynomial.X - 1 : Polynomial ℝ) ∣ H 0 i := by
  fin_cases i
  · exact False.elim (hi rfl)
  · exact single_factor p01_eval_one
  · exact dvd_zero _
  · exact single_factor p03_eval_one

theorem Hi0_single (i : Fin 4) (hi : i ≠ 0) :
    (Polynomial.X - 1 : Polynomial ℝ) ∣ H i 0 := by
  have hentry : H i 0 = H 0 i := congrFun (congrFun H_symmetric 0) i
  rw [hentry]
  exact H0i_single i hi

theorem literal_H3_pole_divisibility :
    let H : Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
      ![![(Polynomial.C (1/128 : ℝ) + Polynomial.X * (Polynomial.C (95/64 : ℝ) + Polynomial.X * (Polynomial.C (-369/128 : ℝ) + Polynomial.X * (Polynomial.C (-237/128 : ℝ) + Polynomial.X * (Polynomial.C (1563/256 : ℝ) + Polynomial.X * (Polynomial.C (25/4 : ℝ) + Polynomial.X * (Polynomial.C (-3491/128 : ℝ) + Polynomial.X * (Polynomial.C (5915/256 : ℝ) + Polynomial.X * (Polynomial.C (855/128 : ℝ) + Polynomial.X * (Polynomial.C (-4833/256 : ℝ) + Polynomial.X * (Polynomial.C (1857/256 : ℝ) + Polynomial.X * 0))))))))))), (Polynomial.C (-13/256 : ℝ) + Polynomial.X * (Polynomial.C (-99/128 : ℝ) + Polynomial.X * (Polynomial.C (711/64 : ℝ) + Polynomial.X * (Polynomial.C (-5959/128 : ℝ) + Polynomial.X * (Polynomial.C (18833/256 : ℝ) + Polynomial.X * (Polynomial.C (-6041/128 : ℝ) + Polynomial.X * (Polynomial.C (1047/128 : ℝ) + Polynomial.X * (Polynomial.C (3569/256 : ℝ) + Polynomial.X * (Polynomial.C (-1581/64 : ℝ) + Polynomial.X * (Polynomial.C (3195/256 : ℝ) + Polynomial.X * 0)))))))))), 0, (Polynomial.C (235/256 : ℝ) + Polynomial.X * (Polynomial.C (-707/256 : ℝ) + Polynomial.X * (Polynomial.C (-39/256 : ℝ) + Polynomial.X * (Polynomial.C (-2069/256 : ℝ) + Polynomial.X * (Polynomial.C (8587/256 : ℝ) + Polynomial.X * (Polynomial.C (-1023/128 : ℝ) + Polynomial.X * (Polynomial.C (-6487/128 : ℝ) + Polynomial.X * (Polynomial.C (3287/128 : ℝ) + Polynomial.X * (Polynomial.C (7335/256 : ℝ) + Polynomial.X * (Polynomial.C (-153/8 : ℝ) + Polynomial.X * 0))))))))))],
      ![(Polynomial.C (-13/256 : ℝ) + Polynomial.X * (Polynomial.C (-99/128 : ℝ) + Polynomial.X * (Polynomial.C (711/64 : ℝ) + Polynomial.X * (Polynomial.C (-5959/128 : ℝ) + Polynomial.X * (Polynomial.C (18833/256 : ℝ) + Polynomial.X * (Polynomial.C (-6041/128 : ℝ) + Polynomial.X * (Polynomial.C (1047/128 : ℝ) + Polynomial.X * (Polynomial.C (3569/256 : ℝ) + Polynomial.X * (Polynomial.C (-1581/64 : ℝ) + Polynomial.X * (Polynomial.C (3195/256 : ℝ) + Polynomial.X * 0)))))))))), (Polynomial.C (477/256 : ℝ) + Polynomial.X * (Polynomial.C (-37/16 : ℝ) + Polynomial.X * (Polynomial.C (-1003/128 : ℝ) + Polynomial.X * (Polynomial.C (7617/256 : ℝ) + Polynomial.X * (Polynomial.C (-53/2 : ℝ) + Polynomial.X * (Polynomial.C (-321/256 : ℝ) + Polynomial.X * (Polynomial.C (21/64 : ℝ) + Polynomial.X * (Polynomial.C (-2603/256 : ℝ) + Polynomial.X * (Polynomial.C (271/16 : ℝ) + Polynomial.X * 0))))))))), 0, (Polynomial.C (7/64 : ℝ) + Polynomial.X * (Polynomial.C (17/16 : ℝ) + Polynomial.X * (Polynomial.C (-927/128 : ℝ) + Polynomial.X * (Polynomial.C (879/64 : ℝ) + Polynomial.X * (Polynomial.C (-1733/128 : ℝ) + Polynomial.X * (Polynomial.C (-559/32 : ℝ) + Polynomial.X * (Polynomial.C (9561/256 : ℝ) + Polynomial.X * (Polynomial.C (1271/128 : ℝ) + Polynomial.X * (Polynomial.C (-6287/256 : ℝ) + Polynomial.X * 0)))))))))],
      ![0, 0, (Polynomial.C (147/256 : ℝ) + Polynomial.X * (Polynomial.C (103/256 : ℝ) + Polynomial.X * (Polynomial.C (-121/32 : ℝ) + Polynomial.X * (Polynomial.C (481/256 : ℝ) + Polynomial.X * (Polynomial.C (127/64 : ℝ) + Polynomial.X * (Polynomial.C (-11/128 : ℝ) + Polynomial.X * (Polynomial.C (-183/128 : ℝ) + Polynomial.X * (Polynomial.C (-69/64 : ℝ) + Polynomial.X * (Polynomial.C (241/256 : ℝ) + Polynomial.X * 0))))))))), 0],
      ![(Polynomial.C (235/256 : ℝ) + Polynomial.X * (Polynomial.C (-707/256 : ℝ) + Polynomial.X * (Polynomial.C (-39/256 : ℝ) + Polynomial.X * (Polynomial.C (-2069/256 : ℝ) + Polynomial.X * (Polynomial.C (8587/256 : ℝ) + Polynomial.X * (Polynomial.C (-1023/128 : ℝ) + Polynomial.X * (Polynomial.C (-6487/128 : ℝ) + Polynomial.X * (Polynomial.C (3287/128 : ℝ) + Polynomial.X * (Polynomial.C (7335/256 : ℝ) + Polynomial.X * (Polynomial.C (-153/8 : ℝ) + Polynomial.X * 0)))))))))), (Polynomial.C (7/64 : ℝ) + Polynomial.X * (Polynomial.C (17/16 : ℝ) + Polynomial.X * (Polynomial.C (-927/128 : ℝ) + Polynomial.X * (Polynomial.C (879/64 : ℝ) + Polynomial.X * (Polynomial.C (-1733/128 : ℝ) + Polynomial.X * (Polynomial.C (-559/32 : ℝ) + Polynomial.X * (Polynomial.C (9561/256 : ℝ) + Polynomial.X * (Polynomial.C (1271/128 : ℝ) + Polynomial.X * (Polynomial.C (-6287/256 : ℝ) + Polynomial.X * 0))))))))), 0, (Polynomial.C (-229/256 : ℝ) + Polynomial.X * (Polynomial.C (1361/256 : ℝ) + Polynomial.X * (Polynomial.C (-5979/256 : ℝ) + Polynomial.X * (Polynomial.C (9055/256 : ℝ) + Polynomial.X * (Polynomial.C (2533/256 : ℝ) + Polynomial.X * (Polynomial.C (-8533/256 : ℝ) + Polynomial.X * (Polynomial.C (-759/64 : ℝ) + Polynomial.X * (Polynomial.C (685/32 : ℝ) + Polynomial.X * (Polynomial.C (-551/128 : ℝ) + Polynomial.X * 0)))))))))]];
    H.transpose = H ∧
      ((Polynomial.X - 1 : Polynomial ℝ)^2 ∣ H 0 0) ∧
      (∀ i : Fin 4, i ≠ 0 →
        (Polynomial.X - 1 : Polynomial ℝ) ∣ H 0 i) ∧
      (∀ i : Fin 4, i ≠ 0 →
        (Polynomial.X - 1 : Polynomial ℝ) ∣ H i 0) := by
  change H.transpose = H ∧
    ((Polynomial.X - 1 : Polynomial ℝ)^2 ∣ H 0 0) ∧
    (∀ i : Fin 4, i ≠ 0 → (Polynomial.X - 1 : Polynomial ℝ) ∣ H 0 i) ∧
    (∀ i : Fin 4, i ≠ 0 → (Polynomial.X - 1 : Polynomial ℝ) ∣ H i 0)
  exact ⟨H_symmetric, H00_double, H0i_single, Hi0_single⟩

end CPhysZeroCorrectionBlock3PoleDivisibility165
