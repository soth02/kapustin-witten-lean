import CPhysData
import Mathlib.Algebra.Polynomial.Roots
set_option autoImplicit false
open scoped Matrix
namespace CPhysZeroCorrectionBlock1PoleDivisibility165

/-- The literal kernel/kernel entry of `H_1`, verbatim from the frozen statement. -/
noncomputable def h00 : Polynomial ℝ :=
  (Polynomial.C (67/256 : ℝ) + Polynomial.X * (Polynomial.C (5/32 : ℝ) + Polynomial.X * (Polynomial.C (-1003/256 : ℝ) + Polynomial.X * (Polynomial.C (2899/256 : ℝ) + Polynomial.X * (Polynomial.C (-757/64 : ℝ) + Polynomial.X * (Polynomial.C (357/256 : ℝ) + Polynomial.X * (Polynomial.C (13/4 : ℝ) + Polynomial.X * (Polynomial.C (509/256 : ℝ) + Polynomial.X * (Polynomial.C (45/64 : ℝ) + Polynomial.X * (Polynomial.C (-2131/256 : ℝ) + Polynomial.X * (Polynomial.C (639/128 : ℝ) + Polynomial.X * 0)))))))))))

/-- Exact quotient of `h00` by `(X - 1)^2` (synthetic division, scripts/quotient.py). -/
noncomputable def q00 : Polynomial ℝ :=
  Polynomial.C (67/256 : ℝ) + Polynomial.X * (Polynomial.C (87/128 : ℝ) +
  Polynomial.X * (Polynomial.C (-361/128 : ℝ) + Polynomial.X * (Polynomial.C (1281/256 : ℝ) +
  Polynomial.X * (Polynomial.C (1 : ℝ) + Polynomial.X * (Polynomial.C (-103/64 : ℝ) +
  Polynomial.X * (Polynomial.C (-31/32 : ℝ) + Polynomial.X * (Polynomial.C (425/256 : ℝ) +
  Polynomial.X * Polynomial.C (639/128 : ℝ))))))))

theorem h00_factor : h00 = (Polynomial.X - 1 : Polynomial ℝ)^2 * q00 := by
  apply Polynomial.funext
  intro x
  simp only [h00, q00, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_zero]
  ring

theorem h00_double_root : (Polynomial.X - 1 : Polynomial ℝ)^2 ∣ h00 :=
  ⟨q00, h00_factor⟩

theorem literal_H1_pole_divisibility :
    let H : Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
      ![![(Polynomial.C (67/256 : ℝ) + Polynomial.X * (Polynomial.C (5/32 : ℝ) + Polynomial.X * (Polynomial.C (-1003/256 : ℝ) + Polynomial.X * (Polynomial.C (2899/256 : ℝ) + Polynomial.X * (Polynomial.C (-757/64 : ℝ) + Polynomial.X * (Polynomial.C (357/256 : ℝ) + Polynomial.X * (Polynomial.C (13/4 : ℝ) + Polynomial.X * (Polynomial.C (509/256 : ℝ) + Polynomial.X * (Polynomial.C (45/64 : ℝ) + Polynomial.X * (Polynomial.C (-2131/256 : ℝ) + Polynomial.X * (Polynomial.C (639/128 : ℝ) + Polynomial.X * 0))))))))))), 0, 0, 0],
      ![0, (Polynomial.C (31/256 : ℝ) + Polynomial.X * (Polynomial.C (11/128 : ℝ) + Polynomial.X * (Polynomial.C (-1517/128 : ℝ) + Polynomial.X * (Polynomial.C (559/16 : ℝ) + Polynomial.X * (Polynomial.C (-3987/256 : ℝ) + Polynomial.X * (Polynomial.C (-8047/256 : ℝ) + Polynomial.X * (Polynomial.C (1355/128 : ℝ) + Polynomial.X * (Polynomial.C (1813/64 : ℝ) + Polynomial.X * (Polynomial.C (-1981/128 : ℝ) + Polynomial.X * 0))))))))), 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]];
    H.transpose = H ∧
      ((Polynomial.X - 1 : Polynomial ℝ)^2 ∣ H 0 0) ∧
      (∀ i : Fin 4, i ≠ 0 →
        (Polynomial.X - 1 : Polynomial ℝ) ∣ H 0 i) ∧
      (∀ i : Fin 4, i ≠ 0 →
        (Polynomial.X - 1 : Polynomial ℝ) ∣ H i 0)  := by
  intro H
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · exact h00_double_root
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    all_goals exact dvd_zero _
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    all_goals exact dvd_zero _
end CPhysZeroCorrectionBlock1PoleDivisibility165
