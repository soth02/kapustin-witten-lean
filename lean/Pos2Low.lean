import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Input2L4Pos2605

noncomputable def raw (x k : ℝ) : Fin 4 → Fin 4 → ℝ := ![![(12 * x ^ 2 * k - 5 * x ^ 2 - 4 * x * k ^ 2 + 4 * x * k - 3 * x - 8) /
          (4 * x * (x - 1)) + 1 / (4 * x) + 3 / 16, x - 1, -(2 * x * k - x - 2) / 2, x - 1],
      ![x - 1, (1 - x) / 2 * ((4 * x ^ 2 * k - 9 * x ^ 2 - 4 * x * k ^ 2 + 4 * x * k + 13 * x - 8) /
          (4 * x * (x - 1)) + 1 / (4 * x) + 3 / 16), (x - 1) * (x + 1), -(x * (2 * k - 1)) / 4],
      ![-(2 * x * k - x - 2) / 2, (x - 1) * (x + 1), x * (1 - x) * ((4 * x ^ 2 * k - 9 * x ^ 2 -
          4 * x * k ^ 2 + 4 * x * k + 21 * x - 16) / (4 * x * (x - 1)) + 1 / (4 * x) + 3 / 16),
        (x - 1) * (x + 2)],
      ![x - 1, -(x * (2 * k - 1)) / 4, (x - 1) * (x + 2), x / 2 * (-(4 * x ^ 2 * k + 5 * x ^ 2 +
          4 * x * k ^ 2 - 4 * x * k - 13 * x + 8) / (4 * x * (x - 1)) + 1 / (4 * x) + 3 / 16)]]

noncomputable def simplified (x : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![(79*x+36)/(16*x), x-1, (2-3*x)/2, x-1],
    ![x-1, (x^2-21*x+36)/(32*x), (x-1)*(x+1), -3*x/4],
    ![(2-3*x)/2, (x-1)*(x+1), (x^2-53*x+68)/16, (x-1)*(x+2)],
    ![x-1, -3*x/4, (x-1)*(x+2), (49*x^2-21*x+36)/(32*(1-x))]]

theorem entry00 (x : ℝ) (hx : x ≠ 0) (hx' : x - 1 ≠ 0) :
    raw x 2 0 0 = (79*x+36)/(16*x) := by
  simp only [raw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hnx : 1-x ≠ 0 := by intro h; apply hx'; linarith
  field_simp [hx, hx', hnx]
  <;> ring
theorem entry11 (x : ℝ) (hx : x ≠ 0) (hx' : x - 1 ≠ 0) :
    raw x 2 1 1 = (x^2-21*x+36)/(32*x) := by
  simp only [raw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hnx : 1-x ≠ 0 := by intro h; apply hx'; linarith
  field_simp [hx, hx', hnx]
  <;> ring
theorem entry22 (x : ℝ) (hx : x ≠ 0) (hx' : x - 1 ≠ 0) :
    raw x 2 2 2 = (x^2-53*x+68)/16 := by
  simp only [raw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hnx : 1-x ≠ 0 := by intro h; apply hx'; linarith
  field_simp [hx, hx', hnx]
  <;> ring
theorem entry33 (x : ℝ) (hx : x ≠ 0) (hx' : x - 1 ≠ 0) :
    raw x 2 3 3 = (49*x^2-21*x+36)/(32*(1-x)) := by
  simp only [raw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hnx : 1-x ≠ 0 := by intro h; apply hx'; linarith
  field_simp [hx, hx', hnx]
  <;> ring

theorem raw_eq_simplified (x : ℝ) (hx : x ≠ 0) (hx' : x - 1 ≠ 0) :
    raw x 2 = simplified x := by
  have e02 : -(2*x*2-x-2)/2 = (2-3*x)/2 := by ring
  have e13 : -(x*(2*2-1))/4 = -3*x/4 := by ring
  exact (congrArg₂ Matrix.vecCons ((congrArg₂ Matrix.vecCons (entry00 x hx hx') (congrArg₂ Matrix.vecCons (rfl) (congrArg₂ Matrix.vecCons (e02) (congrArg₂ Matrix.vecCons (rfl) rfl))))) (congrArg₂ Matrix.vecCons ((congrArg₂ Matrix.vecCons (rfl) (congrArg₂ Matrix.vecCons (entry11 x hx hx') (congrArg₂ Matrix.vecCons (rfl) (congrArg₂ Matrix.vecCons (e13) rfl))))) (congrArg₂ Matrix.vecCons ((congrArg₂ Matrix.vecCons (e02) (congrArg₂ Matrix.vecCons (rfl) (congrArg₂ Matrix.vecCons (entry22 x hx hx') (congrArg₂ Matrix.vecCons (rfl) rfl))))) (congrArg₂ Matrix.vecCons ((congrArg₂ Matrix.vecCons (rfl) (congrArg₂ Matrix.vecCons (e13) (congrArg₂ Matrix.vecCons (rfl) (congrArg₂ Matrix.vecCons (entry33 x hx hx') rfl))))) rfl))))

theorem numerator2 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < -512*x^4 + 1103*x^3 - 2135*x^2 + 2088*x + 1296 := by
  have hy : 0 < 1-x := by linarith
  have h : -512*x^4 + 1103*x^3 - 2135*x^2 + 2088*x + 1296 =
      1296*(1-x)^4 + 7272*x*(1-x)^3 + 11905*x^2*(1-x)^2 +
      8281*x^3*(1-x) + 1840*x^4 := by ring
  rw [h]
  positivity

theorem numerator3 (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    0 < -65536*x^6 + 50191*x^5 + 6542*x^4 + 149031*x^3 -
      245588*x^2 + 45648*x + 88128 := by
  have hy : 0 < 1-x := by linarith
  have h : -65536*x^6 + 50191*x^5 + 6542*x^4 + 149031*x^3 -
      245588*x^2 + 45648*x + 88128 =
      88128*(1-x)^6 + 574416*x*(1-x)^5 + 1304572*x^2*(1-x)^4 +
      1385719*x^3*(1-x)^3 + 758507*x^4*(1-x)^2 +
      285024*x^5*(1-x) + 28416*x^6 := by ring
  rw [h]
  positivity

theorem minor2 (x : ℝ) (hx : x ≠ 0) :
    simplified x 0 0 * simplified x 1 1 - simplified x 0 1 ^ 2 =
      (-512*x^4 + 1103*x^3 - 2135*x^2 + 2088*x + 1296)/(512*x^2) := by
  simp only [simplified, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [hx]
  <;> ring

theorem minor3 (x : ℝ) (hx : x ≠ 0) :
    simplified x 0 0 * (simplified x 1 1 * simplified x 2 2 - simplified x 1 2 ^ 2) -
      simplified x 0 1 * (simplified x 0 1 * simplified x 2 2 - simplified x 1 2 * simplified x 0 2) +
      simplified x 0 2 * (simplified x 0 1 * simplified x 1 2 - simplified x 1 1 * simplified x 0 2) =
      (-65536*x^6 + 50191*x^5 + 6542*x^4 + 149031*x^3 - 245588*x^2 + 45648*x + 88128)/(8192*x^2) := by
  simp only [simplified, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [hx]
  <;> ring

theorem raw_positive (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (∀ i j : Fin 4, (raw x 2) i j = (raw x 2) j i) ∧ 0 < (raw x 2) 0 0 ∧ 0 < (raw x 2) 0 0 * (raw x 2) 1 1 - (raw x 2) 0 1 ^ 2 ∧
      0 < (raw x 2) 0 0 * ((raw x 2) 1 1 * (raw x 2) 2 2 - (raw x 2) 1 2 ^ 2) - (raw x 2) 0 1 * ((raw x 2) 0 1 * (raw x 2) 2 2 - (raw x 2) 1 2 * (raw x 2) 0 2) +
        (raw x 2) 0 2 * ((raw x 2) 0 1 * (raw x 2) 1 2 - (raw x 2) 1 1 * (raw x 2) 0 2) := by
  have hx : x ≠ 0 := hx0.ne'
  have hx' : x - 1 ≠ 0 := by linarith
  rw [raw_eq_simplified x hx hx']
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · change 0 < (79*x+36)/(16*x)
    positivity
  · rw [minor2 x hx]
    exact div_pos (numerator2 x hx0 hx1) (by positivity)
  · rw [minor3 x hx]
    exact div_pos (numerator3 x hx0 hx1) (by positivity)


theorem pos2_low (x k : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hk : k = 2) (R : Fin 4 → Fin 4 → ℝ)
    (hR : R = ![![(12 * x ^ 2 * k - 5 * x ^ 2 - 4 * x * k ^ 2 + 4 * x * k - 3 * x - 8) /
          (4 * x * (x - 1)) + 1 / (4 * x) + 3 / 16, x - 1, -(2 * x * k - x - 2) / 2, x - 1],
      ![x - 1, (1 - x) / 2 * ((4 * x ^ 2 * k - 9 * x ^ 2 - 4 * x * k ^ 2 + 4 * x * k + 13 * x - 8) /
          (4 * x * (x - 1)) + 1 / (4 * x) + 3 / 16), (x - 1) * (x + 1), -(x * (2 * k - 1)) / 4],
      ![-(2 * x * k - x - 2) / 2, (x - 1) * (x + 1), x * (1 - x) * ((4 * x ^ 2 * k - 9 * x ^ 2 -
          4 * x * k ^ 2 + 4 * x * k + 21 * x - 16) / (4 * x * (x - 1)) + 1 / (4 * x) + 3 / 16),
        (x - 1) * (x + 2)],
      ![x - 1, -(x * (2 * k - 1)) / 4, (x - 1) * (x + 2), x / 2 * (-(4 * x ^ 2 * k + 5 * x ^ 2 +
          4 * x * k ^ 2 - 4 * x * k - 13 * x + 8) / (4 * x * (x - 1)) + 1 / (4 * x) + 3 / 16)]]) :
    (∀ i j : Fin 4, R i j = R j i) ∧ 0 < R 0 0 ∧ 0 < R 0 0 * R 1 1 - R 0 1 ^ 2 ∧
      0 < R 0 0 * (R 1 1 * R 2 2 - R 1 2 ^ 2) - R 0 1 * (R 0 1 * R 2 2 - R 1 2 * R 0 2) +
        R 0 2 * (R 0 1 * R 1 2 - R 1 1 * R 0 2) := by
  subst k
  subst R
  exact raw_positive x hx0 hx1


end Input2L4Pos2605
